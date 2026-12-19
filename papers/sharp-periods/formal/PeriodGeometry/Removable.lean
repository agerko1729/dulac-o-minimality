module

public import PeriodGeometry.Translate
public import PeriodGeometry.Reflection
public import Mathlib.Analysis.Complex.MeanValue

@[expose] public section

/-!
# Removing the coordinate hyperplanes

A continuous function analytic away from the hyperplanes is
analytic across them. Average along a single diagonal complex
line. The interior meets each hyperplane at most once, and the
circle passes only through analytic points. Analyticity in all
the parameters follows from integration along the compact arc.
-/

noncomputable section

set_option autoImplicit false

open Set Metric MeasureTheory SharpLN.LN
open scoped Topology

namespace SharpPeriods.Boxes

variable {n : ℕ}

private def shift (x : Space n) (z : ℂ) : Space n := fun i => x i + z

private theorem shift_cont : Continuous (fun p : Space n × ℂ => shift p.1 p.2) :=
  continuous_pi fun i => ((continuous_apply i).comp continuous_fst).add continuous_snd

private theorem shift_diff (x : Space n) (z : ℂ) : DifferentiableAt ℂ (shift x) z :=
  differentiableAt_pi.mpr fun _ => (differentiableAt_const _).add differentiableAt_id

private theorem choose_radius {U : Set (Space n)} (hU : IsOpen U) {x : Space n} (hx : x ∈ U) :
    ∃ R : ℝ, 0 < R ∧ (∀ z ∈ closedBall (0 : ℂ) R, shift x z ∈ U) ∧
      (∀ z ∈ sphere (0 : ℂ) R, ∀ i, shift x z i ≠ 0) := by
  have hh : ∀ᶠ y in 𝓝 x, y ∈ U ∧ (∀ i, x i ≠ 0 → y i ≠ 0) := by
    refine Filter.Eventually.and (hU.mem_nhds hx) (Filter.eventually_all.mpr fun i => ?_)
    by_cases hi : x i = 0
    · simp [hi]
    · exact ((continuous_apply i).continuousAt.eventually_ne hi).mono fun _ h _ => h
  obtain ⟨δ,hδ,h⟩ := Metric.mem_nhds_iff.mp hh
  have hs (z : ℂ) (hz : z ∈ closedBall 0 (δ/2)) : shift x z ∈ ball x δ := by
    refine (dist_pi_lt_iff hδ).mpr fun i => ?_
    simpa [shift, dist_eq_norm] using (mem_closedBall_zero_iff.mp hz).trans_lt (half_lt_self hδ)
  refine ⟨δ/2, half_pos hδ, fun z hz => (h (hs z hz)).1, fun z hz i => ?_⟩
  by_cases hi : x i = 0
  · have hn : z ≠ 0 := by
      intro he
      rw [he, mem_sphere, dist_self] at hz
      linarith
    simpa [shift, hi] using hn
  · exact (h (hs z (sphere_subset_closedBall hz))).2 i hi

private theorem average_analytic {f : Space n → ℂ} {x : Space n} {R : ℝ} (hR : 0 < R)
    (ha : ∀ z ∈ sphere (0 : ℂ) R, AnalyticAt ℂ f (shift x z)) :
    AnalyticAt ℂ (fun y => Real.circleAverage (fun z => f (shift y z)) 0 R) x := by
  let u := fun θ => shift x (circleMap 0 R θ)
  have hu : Continuous u := continuous_pi fun i => continuous_const.add (continuous_circleMap ..)
  have hf := SeriesIntegral.compact_translate (K := Icc 0 (2*Real.pi)) isCompact_Icc hu
    (fun θ _ => ha _ (circleMap_mem_sphere 0 hR.le θ))
  have hsub : AnalyticAt ℂ (fun y : Space n => y-x) x := analyticAt_id.sub analyticAt_const
  rw [← sub_self x] at hf
  have h := hf.comp (f := fun y : Space n => y-x) hsub
  have he (y : Space n) (θ : ℝ) : u θ + (y-x) = shift y (circleMap 0 R θ) := by
    funext i
    simp only [Pi.add_apply, Pi.sub_apply, u, shift]
    abel
  simp only [Function.comp_def, he, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by positivity : 0 ≤ 2*Real.pi)] at h
  simp only [Real.circleAverage, Complex.real_smul]
  exact analyticAt_const.mul h

/-- Joint holomorphy on the complement and continuity on the
full open set suffice. No connectedness assumption is needed. -/
theorem analytic_off_axes {U : Set (Space n)} {f : Space n → ℂ} (ho : IsOpen U)
    (hc : ContinuousOn f U) (ha : ∀ y ∈ U, (∀ i, y i ≠ 0) → AnalyticAt ℂ f y) :
    AnalyticOnNhd ℂ f U := by
  intro x hx
  obtain ⟨R,hR,hB,hS⟩ := choose_radius ho hx
  have hh := average_analytic hR (fun z hz => ha _ (hB z (sphere_subset_closedBall hz)) (hS z hz))
  have he : ∀ᶠ y in 𝓝 x, ∀ z ∈ closedBall (0 : ℂ) R, shift y z ∈ U := by
    apply (isCompact_closedBall ..).eventually_forall_of_forall_eventually
    exact fun z hz => (ho.preimage shift_cont).mem_nhds (hB z hz)
  refine hh.congr ?_
  filter_upwards [he] with y hy
  let S := range (fun i => -y i)
  have h₁ : ContinuousOn (fun z : ℂ => f (shift y z)) (closedBall 0 |R|) := by
    rw [abs_of_pos hR]
    exact hc.comp (fun z _ => (shift_diff y z).continuousAt.continuousWithinAt) hy
  have h₂ : ∀ z ∈ ball (0 : ℂ) |R| \ S, DifferentiableAt ℂ (fun t => f (shift y t)) z := by
    rw [abs_of_pos hR]
    intro z hz
    have hn (i) : shift y z i ≠ 0 := fun h => hz.2 ⟨i, neg_eq_of_add_eq_zero_right h⟩
    exact (ha _ (hy z (ball_subset_closedBall hz.1)) hn).differentiableAt.comp z (shift_diff y z)
  have h := circleAverage_of_differentiable_on_off_countable (countable_range _) h₁ h₂
  have h0 : shift y 0 = y := funext fun _ => add_zero _
  simpa only [h0] using h

end SharpPeriods.Boxes
