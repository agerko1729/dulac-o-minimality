module

public import PeriodTransport.Derivative
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Local bounds from continuous families

No parameter derivative of a lift enters the argument.
-/

namespace SharpPeriods.Transport

open Set MeasureTheory Filter Metric
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## Continuously varying unit lifts

Multiplying each unit lift by the prescribed variation of its
label and summing gives a lift of that variation.
-/

section Family

variable {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
  {m q : ℕ} {K : Set (Space m)} {U : Set T} {P : Fin q → T × Space m → ℝ}

/-- Joint continuity is required only on the compact spatial region. -/
structure Family (K : Set (Space m)) (P : Fin q → T × Space m → ℝ)
    (U : Set T) (v : T → Labels m q) where
  b : T → Field m
  c : T → Labels m q
  smooth : ∀ s ∈ U, ∀ k, ContDiff ℝ 1 (b s k)
  cont : ∀ s ∈ U, ∀ i, Continuous (c s i)
  bJoint : ∀ k, ContinuousOn (fun y : T × Space m => b y.1 k y.2) (U ×ˢ K)
  cJoint : ∀ i, ContinuousOn (fun y : T × Space m => c y.1 i y.2) (U ×ˢ K)
  divJoint : ContinuousOn (fun y : T × Space m => divg (b y.1) y.2) (U ×ˢ K)
  eqn : ∀ s ∈ U, ∀ x ∈ K, ∀ i, v s i x + act (b s) (fiber P s i) x = c s i x * P i (s,x)

def Family.at {v : T → Labels m q} (L : Family K P U v) (s : T) (hs : s ∈ U) :
    Lift K (fiber P s) (v s) :=
  ⟨L.b s,L.c s,L.smooth s hs,L.cont s hs,L.eqn s hs⟩

def Units (K : Set (Space m)) (P : Fin q → T × Space m → ℝ) (U : Set T) : Prop :=
  ∀ j, Nonempty (Family K P U (fun _ => unit m j))

omit [NormedSpace ℝ T] in
theorem Units.pointwise (h : Units K P U) {s : T} (hs : s ∈ U) :
    ∀ j, Nonempty (Lift K (fiber P s) (unit m j)) :=
  fun j => ⟨(Classical.choice (h j)).at s hs⟩

theorem action_joint {b : T → Field m}
    (hb : ∀ k, ContinuousOn (fun y : T × Space m => b y.1 k y.2) (U ×ˢ K))
    {F : T × Space m → ℝ} (hf : ContDiff ℝ 1 F) :
    ContinuousOn (fun y : T × Space m => act (b y.1) (slice F y.1) y.2) (U ×ˢ K) := by
  unfold act
  simp_rw [slice_derivative hf]
  exact (hf.continuous_fderiv one_ne_zero).continuousOn.clm_apply
    (continuousOn_const.prodMk (continuousOn_pi.mpr hb))

def combination {r : ℕ} (v : Labels m q) (b : Fin q → Labels m r) : Labels m r :=
  fun k x => ∑ j, v j x * b j k x

theorem combination_act (v : Labels m q) (b : Fin q → Field m) (f : Space m → ℝ) (x : Space m) :
    act (combination v b) f x = ∑ j, v j x * act (b j) f x := by
  simp_rw [act_sum,combination,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  rw [Finset.sum_comm]

theorem combination_div {v : Labels m q} {b : Fin q → Field m}
    (hv : ∀ j, ContDiff ℝ 1 (v j)) (hb : ∀ j k, ContDiff ℝ 1 (b j k)) (x : Space m) :
    divg (combination v b) x = ∑ j, (v j x * divg (b j) x + act (b j) (v j) x) := by
  have hh k : dir k (combination v b k) x = ∑ j, dir k (scale (v j) (b j) k) x := by
    unfold dir combination scale
    rw [fderiv_fun_sum (fun j _ => ((hv j).mul (hb j k)).differentiable one_ne_zero x)]
    simp only [sum_apply]
  rw [divg]
  simp_rw [hh]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun j _ => divg_scale (hv j) (hb j) x)

theorem Units.lift (hu : Units K P U) (V : Fin q → T × Space m → ℝ)
    (hv : ∀ j, ContDiff ℝ 1 (V j)) : Nonempty (Family K P U (fiber V)) := by
  let L j := Classical.choice (hu j)
  let b s := combination (fiber V s) (fun j => (L j).b s)
  let c s := combination (fiber V s) (fun j => (L j).c s)
  refine ⟨⟨b,c,?_,?_,?_,?_,?_,?_⟩⟩
  · exact fun s hs k => ContDiff.sum (fun j _ => (fiber_smooth hv s j).mul ((L j).smooth s hs k))
  · exact fun s hs i => continuous_finsetSum _ (fun j _ =>
      (fiber_smooth hv s j).continuous.mul ((L j).cont s hs i))
  · exact fun k => continuousOn_finsetSum _ (fun j _ =>
      (hv j).continuous.continuousOn.mul ((L j).bJoint k))
  · exact fun i => continuousOn_finsetSum _ (fun j _ =>
      (hv j).continuous.continuousOn.mul ((L j).cJoint i))
  · have hc : ContinuousOn (fun y : T × Space m => ∑ j, (V j y * divg ((L j).b y.1) y.2 +
        act ((L j).b y.1) (slice (V j) y.1) y.2)) (U ×ˢ K) :=
      continuousOn_finsetSum _ fun j _ =>
        ((hv j).continuous.continuousOn.mul (L j).divJoint).add (action_joint (L j).bJoint (hv j))
    exact hc.congr (fun y hy => combination_div (fiber_smooth hv y.1) (fun j => (L j).smooth y.1 hy.1) _)
  · intro s hs x hx i
    have hh j := (L j).eqn s hs x hx i
    have he : ∑ j, fiber V s j x * (unit m j i x + act ((L j).b s) (fiber P s i) x) =
        ∑ j, fiber V s j x * ((L j).c s i x * P i (s,x)) :=
      Finset.sum_congr rfl fun j _ => congrArg (fiber V s j x * ·) (hh j)
    rw [show act (b s) (fiber P s i) x = _ from combination_act _ _ _ _]
    simpa [c,combination,unit,mul_add,Finset.sum_add_distrib,mul_ite,Finset.sum_mul,mul_assoc] using he

end Family

/-!
## Local bounds from continuous families
-/

section Local

variable {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
  {m q : ℕ} {K : Set (Space m)} {U : Set T}
  {P : Fin q → T × Space m → ℝ} {F : T × Space m → ℝ}

omit [NormedSpace ℝ T] in
theorem Family.size_joint {v : T → Labels m q} (L : Family K P U v) :
    ContinuousOn (fun y : T × Space m => size (L.b y.1) (L.c y.1) y.2) (U ×ˢ K) :=
  L.divJoint.abs.add (continuousOn_const.mul (continuousOn_finsetSum _ fun i _ => (L.cJoint i).abs))

def Family.cost {v : T} (L : Family K P U (fun t => variation P t v))
    (F : T × Space m → ℝ) (y : T × Space m) :=
  budget (transport (L.b y.1) (L.c y.1) (slice F y.1) (source F y.1 v))
    (noise (slice F y.1) (L.c y.1)) y.2

theorem Family.cost_joint {v : T} (L : Family K P U (fun t => variation P t v))
    (hf : ContDiff ℝ 1 F) : ContinuousOn (L.cost F) (U ×ˢ K) := by
  have ha : ContinuousOn (fun y : T × Space m => source F y.1 v y.2) (U ×ˢ K) :=
    ((ds_continuous hf).clm_apply continuous_const).continuousOn
  have hc : ContinuousOn (fun y : T × Space m => potential (L.b y.1) (L.c y.1) y.2) (U ×ˢ K) :=
    L.divJoint.sub (continuousOn_const.mul (continuousOn_finsetSum _ fun i _ => L.cJoint i))
  exact (((ha.add (action_joint L.bJoint hf)).add (hf.continuous.continuousOn.mul hc)).abs).add
    (continuousOn_finsetSum _ fun i _ => ((continuousOn_const.mul hf.continuous.continuousOn).mul
      (L.cJoint i)).abs)

theorem compact_bounds {X I : Type*} [TopologicalSpace X] [Fintype I] {S V : Set X}
    (hS : IsCompact S) (hV : S ⊆ V) {g : I → X → ℝ} (hg : ∀ i, ContinuousOn (g i) V) :
    ∃ C, 0 ≤ C ∧ ∀ i x, x ∈ S → g i x ≤ C := by
  obtain ⟨C,hC⟩ := hS.bddAbove_image
    ((continuousOn_finsetSum Finset.univ fun i _ => (hg i).abs).mono hV)
  exact ⟨max 0 C, le_max_left _ _, fun i x hx => (le_abs_self _).trans
    ((Finset.single_le_sum (fun j _ => abs_nonneg (g j x)) (Finset.mem_univ i)).trans
      ((hC ⟨x,hx,rfl⟩).trans (le_max_right _ _)))⟩

variable [FiniteDimensional ℝ T] {s : T}

theorem local_derivative {ι : Type*} [Fintype ι] (e : Frame T ι) (hk : IsCompact K)
    (hp : ∀ i, ContDiff ℝ 1 (P i)) (hf : ContDiff ℝ 1 F) (hU : IsOpen U)
    (ha : ∀ t ∈ U, Away K (fiber P t)) (hu : Units K P U)
    (hl : ∀ i, Nonempty (Family K P U (fun t => variation P t (e.vec i)))) (hs : s ∈ U) :
    DifferentiableAt ℝ (period K P F) s ∧
      ∀ v (L : Lift K (fiber P s) (variation P s v)),
        fderiv ℝ (period K P F) s v = moment K (fiber P s) (rhs F L) := by
  let E j := Classical.choice (hu j)
  let L i := Classical.choice (hl i)
  obtain ⟨r,hr,hsub⟩ := nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hs)
  have h₁ := (isCompact_closedBall s r).prod hk
  have h₂ : closedBall s r ×ˢ K ⊆ U ×ˢ K := fun _ hx => ⟨hsub hx.1,hx.2⟩
  obtain ⟨C,hC,h₃⟩ := compact_bounds h₁ h₂ (fun j => (E j).size_joint)
  obtain ⟨M,hM,h₄⟩ := compact_bounds h₁ h₂ (fun i => (L i).cost_joint hf)
  have he : Continuous (fun y : T × Space m => envelope (fiber P y.1) y.2) :=
    continuous_finsetProd _ fun i _ => cap_continuous.comp (hp i).continuous
  obtain ⟨B,hB⟩ := h₁.bddAbove_image he.continuousOn
  have h₅ : ball s r ⊆ U := ball_subset_closedBall.trans hsub
  let d : Bounds K P F e (ball s r) :=
    { C := C, M := M, B := B, M_nonneg := hM
      away := fun t ht => ha t (h₅ ht)
      control := fun t ht => ⟨hC, fun j => ⟨(E j).at t (h₅ ht), fun x hx =>
        h₃ j (t,x) ⟨ball_subset_closedBall ht,hx⟩⟩⟩
      cap := fun t ht x hx => hB ⟨(t,x),⟨ball_subset_closedBall ht,hx⟩,rfl⟩
      lifts := fun t ht i => ⟨(L i).at t (h₅ ht), fun x hx =>
        h₄ i (t,x) ⟨ball_subset_closedBall ht,hx⟩⟩ }
  exact period_derivative hk hp hf isOpen_ball d (mem_ball_self hr)

theorem units_derivative (hk : IsCompact K)
    (hp : ∀ i, ContDiff ℝ 1 (P i)) (hf : ContDiff ℝ 1 F) (hU : IsOpen U)
    (ha : ∀ t ∈ U, Away K (fiber P t)) (hu : Units K P U)
    (hv : ∀ v i, ContDiff ℝ 1 (fun y : T × Space m => variation P y.1 v i y.2))
    (hs : s ∈ U) :
    DifferentiableAt ℝ (period K P F) s ∧
      ∀ v (L : Lift K (fiber P s) (variation P s v)),
        fderiv ℝ (period K P F) s v = moment K (fiber P s) (rhs F L) :=
  local_derivative (Frame.ofBasis (Module.finBasis ℝ T)) hk hp hf hU ha hu
    (fun _ => hu.lift _ (hv _)) hs

end Local

end
end SharpPeriods.Transport
