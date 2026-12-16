module

public import DulacOmin.EndpointsFirst
public import Dulac.Flow.GermAlong

@[expose] public section

/-!
# Analytic passages around a finite solution segment

Analytic dependence and uniqueness come from Alex Gerko's
[`Dulac.GermFlow`](https://github.com/agerko1729/hilbert-16-uniform/blob/b415e7ba0ec3fc30b65fb2a4bc1564c7a0f9f2b2/Dulac/Flow/GermAlong.lean).
The field need only be analytic near the reference trajectory. The
time buffer and allowed perturbations are chosen together. Tests on
the closed trajectory and its open interior can differ.
-/

noncomputable section
open Set Filter Topology Dulac Dulac.Surface Hilbert16.Interior.Bridge
namespace DulacOmin.Transport

variable {T : Set Atom} {X : Plane → Plane} {γ : ℝ → Plane} {a t : ℝ} {x y : Plane}

theorem small_open {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {U : Set E} {x : E} (hu : U ∈ 𝓝 x) :
    ∃ W, IsOpen W ∧ x ∈ W ∧ Definable T W ∧ IsCompact (closure W) ∧ closure W ⊆ U := by
  obtain ⟨D,hx,_,hc,hs,⟨A⟩⟩ := small_chart (T := T) hu
  have hd : DefMap T D.U id := A.graph (fun _ _ => analyticAt_id) Code.var
  exact ⟨D.U,D.isOpen,hx,hd.domain,hc,hs⟩

theorem le_definable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {u v : E → ℝ} (hu : DefMap T univ u) (hv : DefMap T univ v) :
    Definable T {w | u w ≤ v w} := by
  have he : {w | u w ≤ v w} = {w | v w < u w}ᶜ := by ext; simp
  rw [he]
  exact (hv.less hu).compl

theorem interval_definable (a b : ℝ) : Definable T (Icc a b) :=
  (le_definable (DefMap.const a) DefMap.var).inter (le_definable DefMap.var (DefMap.const b))

def SolutionAt (X : Plane → Plane) (γ : ℝ → Plane) (t : ℝ) : Prop :=
  HasDerivAt γ (X (γ t)) t ∧ AnalyticAt ℝ X (γ t)

theorem SolutionAt.lift (h : SolutionAt X γ t) :
    GermFlow.Solution (fun p : ℝ × Plane => X p.2) 0 γ t :=
  ⟨h.1,h.2.comp_of_eq analyticAt_snd rfl⟩

/-- Uniform analytic flow, with its graph definable on the time window. -/
structure Window (T : Set Atom) (X : Plane → Plane) (x : Plane) (a : ℝ) where
  U : Set Plane
  isOpen : IsOpen U
  base : x ∈ U
  b : ℝ
  more : a < b
  flow : Plane × ℝ → Plane
  graph : DefMap T (U ×ˢ Icc 0 b) flow
  analytic : AnalyticOnNhd ℝ flow (U ×ˢ Icc 0 b)
  start : ∀ z ∈ U, flow (z,0) = z
  run : ∀ z ∈ U, ∀ s ∈ Icc 0 b, SolutionAt X (fun t => flow (z,t)) s

theorem analytic_window (ha : 0 ≤ a) (h : ∀ t ∈ Icc 0 a, SolutionAt X γ t) :
    Nonempty (Window T X (γ 0) a) := by
  obtain ⟨f,V,hV,δ,hδ,_,hf⟩ := GermFlow.analytic_along 0 ha (fun _ ht => (h _ ht).lift)
  let g := fun w : Plane × ℝ => f (((0:ℝ),w.1),w.2)
  obtain ⟨U,ho,h₀,hd,hc,hs⟩ := small_open (T := T)
    (show {z : Plane | ((0:ℝ),z) ∈ V} ∈ 𝓝 (γ 0) from (continuousAt_const.prodMk continuousAt_id) hV)
  let b := a+δ/2
  have hmore : a < b := lt_add_of_pos_right _ (half_pos hδ)
  have hI : Icc 0 b ⊆ Ioo (-δ) (a+δ) := fun _ ht =>
    ⟨(neg_neg_of_pos hδ).trans_le ht.1,ht.2.trans_lt (add_lt_add_right (half_lt_self hδ) _)⟩
  have hga : AnalyticOnNhd ℝ g (closure U ×ˢ Icc 0 b) := by
    rintro ⟨z,s⟩ ⟨hz,ht⟩
    exact ((hf _ (hs hz)).2 _ (hI ht)).1.comp_of_eq
      ((analyticAt_const.prod analyticAt_fst).prod analyticAt_snd) rfl
  have hsub : U ×ˢ Icc 0 b ⊆ closure U ×ˢ Icc 0 b := prod_mono subset_closure Subset.rfl
  obtain ⟨W,_,hw,_,hg⟩ := compact_analytic_graph (T := T) (hc.prod isCompact_Icc) hga
  let p := DefMap.var (T := T) (X := Plane × ℝ)
  have hD : Definable T (U ×ˢ Icc 0 b) := (p.fst.test hd).inter (p.snd.test (interval_definable 0 b))
  refine ⟨⟨U,ho,h₀,b,hmore,g,DefMap.restrict hg hD (hsub.trans hw),hga.mono hsub,
    fun _ hz => (hf _ (hs (subset_closure hz))).1,fun _ hz _ ht => ?_⟩⟩
  have hv := ((hf _ (hs (subset_closure hz))).2 _ (hI ht)).2
  exact ⟨hv.1,hv.2.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl⟩

variable (A : Window T X x a)

theorem Window.agree (hz : γ 0 ∈ A.U) (h : ∀ s ∈ Icc 0 t, SolutionAt X γ s) (ht : t ≤ A.b) :
    ∀ ⦃s⦄, s ∈ Icc 0 t → γ s = A.flow (γ 0,s) :=
  GermFlow.Solution.unique (g := fun s => A.flow (γ 0,s)) (fun _ hs => (h _ hs).lift)
    (fun _ hs => (A.run _ hz _ ⟨hs.1,hs.2.trans ht⟩).lift) (A.start _ hz).symm

/-- Actual solutions with bounded duration, allowed closed and open traces,
and initial point in the window. -/
def Window.timed (W K : Set Plane) : Set ((Plane × Plane) × ℝ) :=
  {p | p.1.1 ∈ A.U ∧ 0 < p.2 ∧ p.2 ≤ A.b ∧ ∃ γ : ℝ → Plane,
    γ 0 = p.1.1 ∧ γ p.2 = p.1.2 ∧ (∀ s ∈ Icc 0 p.2, SolutionAt X γ s ∧ γ s ∈ W) ∧
    ∀ s ∈ Ioo 0 p.2, γ s ∈ K}

theorem Window.timed_definable {W K : Set Plane} (hw : Definable T W) (hk : Definable T K) :
    Definable T (A.timed W K) := by
  let D := A.U ×ˢ Icc 0 A.b
  have he : A.timed W K = {p | ((p.1.1,p.2),p.1.2) ∈ graphOn D A.flow ∧ 0 < p.2 ∧
      (∀ s ∈ Icc 0 p.2, (p.1.1,s) ∈ D ∩ A.flow ⁻¹' W) ∧
      ∀ s ∈ Ioo 0 p.2, (p.1.1,s) ∈ D ∩ A.flow ⁻¹' K} := by
    ext ⟨⟨z,y⟩,t⟩
    simp only [Window.timed,mem_ofPred_eq]
    constructor
    · rintro ⟨hz,ht,hb,γ,rfl,rfl,h,hk⟩
      have ha := A.agree hz (fun _ hs => (h _ hs).1) hb
      have hD (s) (hs : s ∈ Icc 0 t) : (γ 0,s) ∈ D := ⟨hz,hs.1,hs.2.trans hb⟩
      have hs := right_mem_Icc.mpr ht.le
      exact ⟨⟨hD t hs,(ha hs).symm⟩,ht,fun s hs => ⟨hD s hs,show A.flow (γ 0,s) ∈ W from
        (ha hs) ▸ (h _ hs).2⟩,fun s hs => ⟨hD s (Ioo_subset_Icc_self hs),show A.flow (γ 0,s) ∈ K from
          (ha (Ioo_subset_Icc_self hs)) ▸ hk s hs⟩⟩
    rintro ⟨⟨⟨hz,_,hb⟩,he⟩,ht,hw,hk⟩
    exact ⟨hz,ht,hb,fun s => A.flow (z,s),A.start z hz,he,fun s hs =>
      ⟨A.run z hz s ⟨hs.1,hs.2.trans hb⟩,(hw s hs).2⟩,fun s hs => (hk s hs).2⟩
  rw [he]
  let p := DefMap.var (T := T) (X := (Plane × Plane) × ℝ)
  let q := DefMap.var (T := T) (X := ((Plane × Plane) × ℝ) × ℝ)
  let h := q.fst.fst.fst.pair q.snd
  have hc := (le_definable (DefMap.const (0:ℝ)) q.snd).inter (le_definable q.snd q.fst.snd)
  have ho := (q.snd.test Definable.positive).inter (q.snd.less q.fst.snd)
  exact (((p.fst.fst.pair p.snd).pair p.fst.snd).test A.graph.graph).inter
    ((p.snd.test Definable.positive).inter
      ((hc.imp (h.test (A.graph.preimage hw))).every.inter (ho.imp (h.test (A.graph.preimage hk))).every))

end DulacOmin.Transport
