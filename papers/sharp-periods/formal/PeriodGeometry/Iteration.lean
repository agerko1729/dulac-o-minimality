module

public import PeriodGeometry.Primitive
public import PeriodGeometry.Volterra

@[expose] public section

/-!
# Iterated coordinate integrals with parameters

All estimates are uniform on compact sets in the parameter
domain. Only the single active coordinate must be stable under
radial contraction.
-/

noncomputable section

set_option autoImplicit false

open Matrix SharpLN.LN Set MeasureTheory
open SharpPeriods.Exponential

namespace SharpPeriods.Horizontal

variable {n r : ℕ} {U K : Set (Space n)} {j : Fin n} {A : Space n → Mat r}

abbrev Vector (r : ℕ) := Fin r → ℂ

def HolVec (X : Space n → Vector r) (U : Set (Space n)) : Prop :=
  ∀ a, AnalyticOnNhd ℂ (fun x => X x a) U

def HolMat (M : Space n → Mat r) (U : Set (Space n)) : Prop :=
  ∀ a b, AnalyticOnNhd ℂ (fun x => M x a b) U

theorem HolMat.act (hA : HolMat A U) {X : Space n → Vector r} (hX : HolVec X U) :
    HolVec (fun x => A x *ᵥ X x) U := by
  intro i x hx
  simp only [mulVec, dotProduct]
  exact Finset.analyticAt_fun_sum _ fun k _ => (hA i k x hx).mul (hX k x hx)

def integrate (j : Fin n) (A : Space n → Mat r) (X : Space n → Vector r)
    (x : Space n) (a : Fin r) : ℂ :=
  primitive j (fun y => (A y *ᵥ X y) a) x

def terms (j : Fin n) (A : Space n → Mat r) (V : Space n → Vector r) : ℕ → Space n → Vector r
  | 0 => V
  | k+1 => integrate j A (terms j A V k)

theorem terms_analytic (hs : Stable j U) (hA : HolMat A U) {V : Space n → Vector r}
    (hV : HolVec V U) (k : ℕ) : HolVec (terms j A V k) U := by
  induction k with
  | zero => exact hV
  | succ k ih => exact fun a => primitive_analytic hs (hA.act ih a)

def lineMatrix (j : Fin n) (A : Space n → Mat r) (x : Space n) (t : ℝ) : Mat r :=
  x j • A (ray j x t)

theorem integrate_scale (X : Space n → Vector r) (x : Space n) (a : Fin r) (t : ℝ) :
    integrate j A X (ray j x t) a = ∫ u in 0..t, (lineMatrix j A x u *ᵥ X (ray j x u)) a := by
  simp only [integrate,primitive_scale,lineMatrix,smul_mulVec,Pi.smul_apply,
    smul_eq_mul,intervalIntegral.integral_const_mul]

/-- A finite family of continuous functions on a compact set
has a common nonnegative bound. -/
theorem compact_bound {α ι : Type*} [TopologicalSpace α] [Fintype ι] {K : Set α}
    {f : ι → α → ℂ} (hK : IsCompact K) (hc : ∀ i, ContinuousOn (f i) K) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ K, ∀ i, ‖f i x‖ ≤ B := by
  have h : ContinuousOn (fun x => ∑ i, ‖f i x‖) K :=
    continuousOn_finsetSum _ fun i _ => (hc i).norm
  obtain ⟨B,hB⟩ := (hK.image_of_continuousOn h).bddAbove
  refine ⟨max B 0,le_max_right _ _,fun x hx i => ?_⟩
  exact (Finset.single_le_sum (fun k _ => norm_nonneg (f k x)) (Finset.mem_univ i)).trans
    ((hB (mem_image_of_mem _ hx)).trans (le_max_left _ _))

theorem line_bound (hs : Stable j U) (hA : HolMat A U) (hk : IsCompact K) (hu : K ⊆ U) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ K, ∀ t ∈ Icc 0 1, ∀ a b, ‖lineMatrix j A x t a b‖ ≤ B := by
  let f (i : Fin r × Fin r) (p : Space n × ℝ) := lineMatrix j A p.1 p.2 i.1 i.2
  have hc i : ContinuousOn (f i) (K ×ˢ Icc 0 1) := by
    intro p hp
    have ha := (hA i.1 i.2 _ (hs p.1 (hu hp.1) p.2 hp.2)).continuousAt
    exact (((continuous_apply j).comp continuous_fst).continuousAt.mul
      (ha.comp (f := fun p : Space n × ℝ => ray j p.1 p.2)
      (ray_continuous j).continuousAt)).continuousWithinAt
  obtain ⟨B,hB,h⟩ := compact_bound (hk.prod isCompact_Icc) hc
  exact ⟨B,hB,fun x hx t ht a b => h (x,t) ⟨hx,ht⟩ (a,b)⟩

theorem vector_bound (hs : Stable j U) {V : Space n → Vector r} (hV : HolVec V U)
    (hk : IsCompact K) (hu : K ⊆ U) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ K, ∀ t ∈ Icc (0 : ℝ) 1, ∀ a, ‖V (ray j x t) a‖ ≤ B := by
  let f (i : Fin r) (p : Space n × ℝ) := V (ray j p.1 p.2) i
  have hc i : ContinuousOn (f i) (K ×ˢ Icc 0 1) := fun p hp =>
    ((hV i _ (hs p.1 (hu hp.1) p.2 hp.2)).continuousAt.comp (f := fun p : Space n × ℝ => ray j p.1 p.2)
      (ray_continuous j).continuousAt).continuousWithinAt
  obtain ⟨B,hB,h⟩ := compact_bound (hk.prod isCompact_Icc) hc
  exact ⟨B,hB,fun x hx t ht a => h (x,t) ⟨hx,ht⟩ a⟩

theorem terms_bound (hs : Stable j U) (hA : HolMat A U) {V : Space n → Vector r}
    (hV : HolVec V U) (hk : IsCompact K) (hu : K ⊆ U) :
    ∃ b : ℕ → ℝ, Summable b ∧ ∀ k x, x ∈ K → ∀ t ∈ Icc (0 : ℝ) 1, ∀ i,
      ‖terms j A V k (ray j x t) i‖ ≤ b k := by
  obtain ⟨B,hB,ha⟩ := line_bound hs hA hk hu
  obtain ⟨L,hL,hv⟩ := vector_bound hs hV hk hu
  refine ⟨weight (r*B) L,summable_weight _ _,fun k x hx t ht i => ?_⟩
  have h := successive_bound (A := lineMatrix j A x) (X := fun k (t : ℝ) => terms j A V k (ray j x t))
    hB (ha x hx) (hv x hx) (fun k u _ a => integrate_scale (terms j A V k) x a u) k t ht i
  exact h.trans (mul_le_of_le_one_right (weight_nonneg (by positivity) hL k) (pow_le_one₀ ht.1 ht.2))

end SharpPeriods.Horizontal