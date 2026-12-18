module
public import SaddleQuestion
public import Speissegger.COne.Conclusions
public import DulacOmin.EndpointsCompact

/-! Zero extension on a small product box. -/

@[expose] public section
noncomputable section
open Set Metric Topology Filter Dulac Hilbert16 Hilbert16.Assembly DulacOmin
open Speissegger.Subanalytic
namespace Speissegger.Saddle
set_option autoImplicit false

private abbrev Good {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (S : Set E) :=
  Compatible S ∧ Definable sourceAtoms S

private theorem real_good (p : ℝ) (r : ℝ) : Good (ball p r) := by
  rw [Real.ball_eq_Ioo]
  constructor
  · intro X u K f hf hs
    have h₁ := K.lt (K.const (p-r)) (K.of_maps hf) (hs.mono fun _ h => h.1)
    have h₂ := K.lt (K.of_maps hf) (K.const (p+r)) (hs.mono fun _ h => h.2)
    exact h₁.and h₂
  exact ((DefMap.const (p-r)).less DefMap.var).inter (DefMap.var.less (DefMap.const (p+r)))

private theorem prod_good {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {p : E × F} {r : ℝ}
    (h : Good (ball p.1 r)) (k : Good (ball p.2 r)) : Good (ball p r) := by
  let l := ContinuousLinearMap.fst ℝ E F
  let t := ContinuousLinearMap.snd ℝ E F
  have he : ball p r = l ⁻¹' ball p.1 r ∩ t ⁻¹' ball p.2 r := by
    ext z
    change dist z p < r ↔ dist z.1 p.1 < r ∧ dist z.2 p.2 < r
    exact max_lt_iff
  rw [he]
  exact ⟨Compatible.inter (Compatible.pull h.1 l) (Compatible.pull k.1 t),
    (h.2.pull l).inter (k.2.pull t)⟩

private theorem params_good {m : ℕ} (a : Param m) {r : ℝ} (hr : 0 < r) :
    Good (ball a r) := by
  let l (i : Fin m) : Param m →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have he : ball a r = ⋂ i, l i ⁻¹' ball (a i) r := by
    ext z
    simp only [mem_ball,mem_iInter,mem_preimage]
    exact dist_pi_lt_iff hr
  constructor
  · intro X u K f hf hs
    have h (i : Fin m) : ∀ᶠ x in u.l, dist (f x i) (a i) < r :=
      Compatible.pull (real_good (a i) r).1 (l i) K hf (hs.mono fun _ hx => (dist_pi_lt_iff hr).mp hx i)
    exact (eventually_all.mpr h).mono fun _ hx => (dist_pi_lt_iff hr).mpr hx
  rw [he]
  exact Definable.finite_iInter fun i => (real_good (a i) r).2.pull (l i)

theorem good {m : ℕ} (b : Param m × Plane) {r : ℝ} (hr : 0 < r) :
    Compatible (ball b r) ∧ Definable sourceAtoms (ball b r) :=
  prod_good (params_good b.1 hr) (prod_good (real_good b.2.1 r) (real_good b.2.2 r))

/-- In a compact analytic neighbourhood, the zero extension respects
the algebra of every order cut, including cuts tending to the boundary. -/
theorem mono {m : ℕ} {V : Param m × Plane → Plane} {b : Param m × Plane} {r : ℝ}
    (hr : 0 < r) (ha : AnalyticOnNhd ℝ V (closedBall b r)) :
    Recovery.MonotoneFamily sourceAtoms ((ball b r).indicator V) := by
  let D := ball b r
  obtain ⟨hc,hd⟩ := good b hr
  have ha' : AnalyticOnNhd ℝ V D := fun z hz => ha z (ball_subset_closedBall hz)
  have hs : Respects (D.indicator V) := by
    intro X p K f hf L
    by_cases hh : ∀ᶠ x in p.u, f x ∈ D
    · have h : closedBall b r ∈ p.u.map f := hh.mono fun _ hz => ball_subset_closedBall hz
      obtain ⟨z,hz,ht⟩ := (isCompact_closedBall b r).ultrafilter_le_nhds' _ h
      refine K.congr (K.maps_analytic hf (K.lift_maps hf ht) (ha z hz) L) ?_
      filter_upwards [hc K hf hh] with x hx
      exact congrArg L (indicator_of_mem hx V).symm
    refine K.congr (K.const (L 0)) ?_
    filter_upwards [hc.compl K hf (Ultrafilter.eventually_not.mpr hh)] with x hx
    exact congrArg L (indicator_of_notMem hx V).symm
  have hr' : COne.RegularDomain D V := by
    intro a
    refine ⟨isOpen_ball.preimage (continuous_const.prodMk continuous_id),?_⟩
    intro z hz
    exact ((ha' (a,z) hz).comp (analyticAt_const.prod analyticAt_id)).contDiffAt.contDiffWithinAt
  obtain ⟨U,_,hi,_,hu⟩ := compact_analytic_graph (T := sourceAtoms) (isCompact_closedBall b r) ha
  have hmap : DefMap sourceAtoms U V := hu
  have hd' : DefMap sourceAtoms D V := hmap.restrict hd (ball_subset_closedBall.trans hi)
  intro Q _ _ _ f H hf hh i
  exact Subanalytic.Phase.coverage.monotone (A := Param m) (V := D.indicator V)
    hs hr'.extended (COne.indicator_definable hd') hf hh i

end Speissegger.Saddle
