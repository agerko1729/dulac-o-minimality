module

public import DulacOmin.EndpointsCharts
public import DulacOmin.Language
public import Hilbert16.Interior.BridgeDomain

@[expose] public section

/-!
# Local and compact analytic graphs

The finite cover argument gives an open neighborhood of the whole compact
set with a definable graph. It does not require that the compact set itself
be definable.
-/

noncomputable section
open Set Filter Topology Hilbert16 Hilbert16.Interior Hilbert16.Interior.Bridge

namespace DulacOmin

variable {X Y : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  {T : Set Atom} {U : Set X} {f : X → Y}

theorem Chart.graph (A : Chart T U) (ha : AnalyticOnNhd ℝ f U) (hc : Code T U f) :
    Definable T (graphOn U f) := by
  let F := fun x => (A.map x, f (A.map x))
  have he : graphOn U f = range F := by
    ext w
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨x, hx⟩ := A.onto _ hw
      exact ⟨x, Prod.ext hx ((congrArg f hx).trans hf)⟩
    rintro ⟨x, rfl⟩
    exact ⟨A.into x, rfl⟩
  rw [he]
  apply Definable.range
  · exact fun x _ => (A.analytic x).prod ((ha _ (A.into x)).comp (A.analytic x))
  exact A.code.pair (hc.comp A.code (fun x _ => A.into x))

/-- A charted box with polynomial margins and compact closure inside the
given neighborhood. The norm on the original space can be arbitrary. -/
theorem small_chart {x : X} (hU : U ∈ 𝓝 x) :
    ∃ D : Domain X, x ∈ D.U ∧ Margins D ∧ IsCompact (closure D.U) ∧
      closure D.U ⊆ U ∧ Nonempty (Chart T D.U) := by
  let n := Module.finrank ℝ X
  let E := Fin n → ℝ
  let e : X ≃L[ℝ] E := ContinuousLinearEquiv.ofFinrankEq (by simp [E, n])
  let u : X → E := fun y => e (y - x)
  let v : E → X := fun z => e.symm z + x
  have hu (y) : AnalyticAt ℝ u y :=
    (e.toContinuousLinearMap.analyticAt _).comp (analyticAt_id.sub analyticAt_const)
  have hv (z) : AnalyticAt ℝ v z :=
    (e.symm.toContinuousLinearMap.analyticAt z).add analyticAt_const
  have huc : Code ∅ univ u := (Code.var.sub (Code.const x)).apply e.toContinuousLinearMap
  have hvc : Code T univ v := (Code.linear e.symm.toContinuousLinearMap).add (Code.const x)
  have hvu (y) : v (u y) = y := by simp [v, u]
  have huv (z) : u (v z) = z := by simp [v, u]
  have h₀ : U ∈ 𝓝 (v 0) := by simpa [v] using hU
  obtain ⟨d, hd, hs⟩ := Metric.mem_nhds_iff.mp ((hv 0).continuousAt h₀)
  let D := (ampBox (n := n) (d / 2)).pull u hu
  have hD (y) : y ∈ D.U ↔ ‖u y‖ < d / 2 := mem_ampBox (half_pos hd) (u y)
  let K := v '' Metric.closedBall 0 (d / 2)
  have hk : IsCompact K := (isCompact_closedBall _ _).image
    (continuous_iff_continuousAt.mpr fun z => (hv z).continuousAt)
  have hDK : closure D.U ⊆ K := by
    apply closure_minimal _ hk.isClosed
    intro y hy
    exact ⟨u y, mem_closedBall_zero_iff.mpr ((hD y).mp hy).le, hvu y⟩
  have hKU : K ⊆ U := by
    rintro _ ⟨z, hz, rfl⟩
    exact hs (Metric.closedBall_subset_ball (half_lt_self hd) hz)
  refine ⟨D, (hD x).mpr ?_, (Margins.amplitudes _).pull huc,
    hk.of_isClosed_subset isClosed_closure hDK, hDK.trans hKU, ?_⟩
  · simpa [u] using half_pos hd
  let A := Chart.amplitudes (T := T) (n := n) (half_pos hd)
  refine ⟨⟨fun y => v (A.map (u y)), ((huc.widen (empty_subset _)).map A.code).map hvc,
    fun y => (hv _).comp ((A.analytic _).comp (hu y)), ?_, ?_⟩⟩
  · intro y
    rw [hD, huv]
    exact A.into _
  intro y hy
  obtain ⟨z, hz⟩ := A.onto _ ((hD y).mp hy)
  exact ⟨v z, by rw [huv, hz, hvu]⟩

theorem compact_analytic_graph {K : Set X} (hK : IsCompact K) (hf : AnalyticOnNhd ℝ f K) :
    ∃ W, IsOpen W ∧ K ⊆ W ∧ AnalyticOnNhd ℝ f W ∧ Definable T (graphOn W f) := by
  classical
  have localGraph (x : K) :
      ∃ U, IsOpen U ∧ (x : X) ∈ U ∧ AnalyticOnNhd ℝ f U ∧ Definable T (graphOn U f) := by
    obtain ⟨D, hx, _, hk, hs, ⟨A⟩⟩ :=
      small_chart (T := T) (hf x x.property).eventually_analyticAt
    have ha : AnalyticOnNhd ℝ f D.U := fun y hy => hs (subset_closure hy)
    exact ⟨D.U, D.isOpen, hx, ha, A.graph ha (Code.compact D.isOpen hk hs)⟩
  choose U ho hm ha he using localGraph
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover U ho
    (fun x hx => mem_iUnion_of_mem (⟨x, hx⟩ : K) (hm ⟨x, hx⟩))
  have hall (t : Finset K) : Definable T (graphOn (⋃ i ∈ t, U i) f) := by
    induction t using Finset.induction_on with
    | empty =>
      have h : graphOn (⋃ i ∈ (∅ : Finset K), U i) f = ∅ := by ext; simp [graphOn]
      rw [h]
      exact Definable.empty
    | @insert i t _ ih =>
      have h : graphOn (⋃ j ∈ insert i t, U j) f =
          graphOn (U i) f ∪ graphOn (⋃ j ∈ t, U j) f := by
        rw [Finset.set_biUnion_insert]
        ext; simp only [graphOn, mem_ofPred_eq, mem_union, or_and_right]
      rw [h]
      exact (he i).union ih
  refine ⟨_, isOpen_biUnion fun i _ => ho i, hs, ?_, hall s⟩
  intro x hx
  obtain ⟨i, _, hi⟩ := mem_iUnion₂.mp hx
  exact ha i x hi

theorem compact_graph {a : Atom} (h : IsCompact (closure a.box)) :
    ∃ W, IsOpen W ∧ a.box ⊆ W ∧ AnalyticOnNhd ℝ a.f W ∧ Definable T (graphOn W a.f) := by
  obtain ⟨W, ho, hs, ha, hg⟩ := compact_analytic_graph (T := T) h a.extension
  exact ⟨W, ho, subset_closure.trans hs, ha, hg⟩

end DulacOmin
