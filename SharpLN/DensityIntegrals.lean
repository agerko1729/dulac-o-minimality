module

public import SharpLN.CountingDensity
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Testing the top counting density

Finite area permits integration against signed, bounded test functions.
Disjointness in the source and the absolute Jacobian on each sheet
give a positive counting current, even if the parametrizations reverse
orientation.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN.Sheets

open Set Function MeasureTheory FiberDescent
open scoped Topology ENNReal

variable {X Y : Type*} {g : X → Y} (p : Split g)

theorem Split.weighted_sum (w : Y → ℝ) (y : Y) :
    w y * (mass g y).toReal = ∑' i, (p.target i).indicator w y := by
  classical
  have hn (i : ℕ) : (p.target i).indicator (fun _ => (1 : ℝ≥0∞)) y ≠ ∞ := by
    by_cases h : y ∈ p.target i <;> simp [h]
  rw [p.mass_eq_tsum, ENNReal.tsum_toReal_eq hn, ← tsum_mul_left]
  apply tsum_congr
  intro i
  by_cases h : y ∈ p.target i <;> simp [h]

theorem Split.integral [MeasurableSpace Y] {μ : Measure Y}
    (hp : ∀ i, MeasurableSet (p.target i)) (ha : ∫⁻ y, mass g y ∂μ ≠ ∞)
    (w : Y → ℝ) (hw : Measurable w) {B : ℝ≥0∞} (hb : B ≠ ∞) (hw' : ∀ y, ‖w y‖ₑ ≤ B) :
    ∫ y, w y * (mass g y).toReal ∂μ = ∑' i, ∫ y in p.target i, w y ∂μ := by
  have hj (i : ℕ) : ∫⁻ y, ‖(p.target i).indicator w y‖ₑ ∂μ ≤ B * μ (p.target i) := by
    rw [← setLIntegral_const, ← lintegral_indicator (hp i)]
    apply lintegral_mono
    intro y
    by_cases hy : y ∈ p.target i <;> simp [hy, hw']
  have hs : ∑' i, ∫⁻ y, ‖(p.target i).indicator w y‖ₑ ∂μ ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hj)
    rw [ENNReal.tsum_mul_left, ← p.unweighted hp]
    exact ENNReal.mul_ne_top hb ha
  simp_rw [p.weighted_sum w]
  rw [integral_tsum (fun i => (hw.indicator (hp i)).aestronglyMeasurable) hs]
  exact tsum_congr fun i => integral_indicator (hp i)

namespace Atlas

variable [TopologicalSpace X] {k : ℕ} {f : X → E k} (a : Atlas f)

theorem pairing (ha : a.area ≠ ∞) (w : E k → ℝ) (hw : Continuous w)
    (hk : HasCompactSupport w) :
    ∫ y, w y • (a.density ha).val y =
      ∑' i, ∫ t in a.domain i, |(fderiv ℝ (a.map i) t).det| • w (a.map i t) := by
  obtain ⟨B, hB⟩ := hk.bddAbove_image hw.norm.continuousOn
  have hb (y : E k) : ‖w y‖ₑ ≤ ENNReal.ofReal B := by
    by_cases h : w y = 0
    · simp [h]
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hB ⟨y, subset_closure h, rfl⟩)
  change ∫ y, w y * (mass f y).toReal = _
  rw [a.split.integral a.measurable_target (a.integral_mass.trans_ne ha) w
    hw.measurable ENNReal.ofReal_ne_top hb]
  apply tsum_congr
  intro i
  rw [← a.image_domain]
  exact integral_image_eq_integral_abs_det_fderiv_smul volume
    (a.measurable_domain i) (a.derivative i) (a.inj i) w

end Atlas
end SharpLN.Sheets
