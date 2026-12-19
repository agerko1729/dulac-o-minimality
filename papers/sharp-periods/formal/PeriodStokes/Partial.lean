module

public import PeriodStokes.Slice

@[expose] public section

/-!
# Bounded derivatives in the interior of the simplex
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Stokes

open SharpLN.LN Set MeasureTheory Cycles Volumes Filter
open scoped Topology

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem derivative_integrable {f : RealSpace n → E} {K : NNReal}
    (hf : LipschitzOnWith K f (simplex n)) (v : RealSpace n) :
    IntegrableOn (fun x => fderiv ℝ f x v) (simplex n) := by
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  have hm : Measurable (fun x => fderiv ℝ f x v) :=
    (continuous_eval_const v).measurable.comp (measurable_fderiv ℝ f)
  have hi : IntegrableOn (fun _ : RealSpace n => (K : ℝ) * ‖v‖) (simplex n) :=
    integrableOn_const (compact_simplex n).measure_lt_top.ne
  refine hi.mono' hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_of_ae (interior_simplex_ae n),ae_restrict_mem
    (compact_simplex n).isClosed.measurableSet] with x hx hm
  have ha : x ∈ interior (simplex n) := hx.mpr hm
  have hd := norm_fderiv_le_of_lipschitzOn ℝ (mem_interior_iff_mem_nhds.mp ha) hf
  exact ((fderiv ℝ f x).le_opNorm v).trans (mul_le_mul_of_nonneg_right hd (norm_nonneg _))

end SharpPeriods.Stokes
