module

public import PeriodStokes.Slice

@[expose] public section

/-!
# Integrating an almost everywhere derivative
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Stokes

open SharpLN.LN Set MeasureTheory Cycles Volumes Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The fundamental theorem with an almost everywhere derivative. -/
theorem ftc {f v : ℝ → E} {a b : ℝ} (hab : a ≤ b) {K : NNReal}
    (hc : LipschitzOnWith K f (Icc a b)) (hi : IntegrableOn v (Icc a b))
    (hd : ∀ᵐ t : ℝ, t ∈ Icc a b → HasDerivAt f (v t) t) :
    ∫ t in Icc a b, v t = f b - f a := by
  refine (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).mpr (fun L => ?_)
  have hl := L.lipschitzWith.comp_lipschitzOnWith hc
  rw [← uIcc_of_le hab] at hl
  have he := hl.absolutelyContinuousOnInterval.integral_deriv_eq_sub
  rw [intervalIntegral.integral_of_le hab,← integral_Icc_eq_integral_Ioc] at he
  rw [← L.integral_comp_comm hi,map_sub]
  refine (integral_congr_ae ?_).trans he
  filter_upwards [ae_restrict_of_ae hd,ae_restrict_mem measurableSet_Icc] with t ht hts
  exact (L.hasFDerivAt.comp_hasDerivAt t (ht hts)).deriv.symm

end SharpPeriods.Stokes
