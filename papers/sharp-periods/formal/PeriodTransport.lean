module

public import PeriodTransport.Volume

@[expose] public section

/-!
# Differential equations for real polynomial periods
-/

namespace SharpPeriods.Transport

open Set MeasureTheory Connection

set_option autoImplicit false

noncomputable section

/-- The positive-domain period, its connection formula, and the vertical relations. -/
def Claims : Prop :=
  ∀ m d q (U : Set (Coeffs m d q)), IsOpen U → PolyUnits U →
    ∀ s ∈ U, Boundary s →
      (∃ A : Poly m →ₗ[ℝ] ℝ, ∀ f, A f = pmoment s f) ∧
      (∀ f, IntegrableOn (quotient s f) (region s) ∧
        pmoment s f = ∫ x in region s, quotient s f x) ∧
      (∀ f, DifferentiableAt ℝ (fun t => pmoment t f) s ∧
        ∀ v b c, Equations (poly s) (poly v) b c →
          fderiv ℝ (fun t => pmoment t f) s v = pmoment s (operator b c f)) ∧
      (∀ b c, Equations (poly s) 0 b c → pmoment s (drift b c) = 0 ∧
        ∀ f, pmoment s (operator b c f) = 0)

theorem verified : Claims := by
  intro m d q U ho hu s hs hb
  exact ⟨⟨functional hu hs hb,fun _ => rfl⟩,
    fun f => ⟨quotient_integrable hu hs hb f,pmoment_eq hb f⟩,
    pmoment_derivative ho hu hs hb,
    fun _ _ hl => ⟨pmoment_vertical hu hs hb hl,pmoment_operator hu hs hb hl⟩⟩

/-- The numerator defining the weighted approximation moves with the input. -/
def VolumeClaims : Prop :=
  ∀ m d l (U : Set (Volumes.Arrangement m d l)), IsOpen U → PolyUnits U →
    ∀ s ∈ U, s ∈ Volumes.admissible m d l →
      Volumes.approximation s = pmoment s (volumePoly s) ∧
      (volumePoly s).totalDegree ≤ (l+1)*d ∧
      DifferentiableAt ℝ Volumes.approximation s ∧
      ∀ v b c, Equations (poly s) (poly v) b c →
        fderiv ℝ Volumes.approximation s v = pmoment s (volumeDerivative s b c)

theorem volume_verified : VolumeClaims := by
  intro m d l U ho hu s hs hb
  exact ⟨volume_moment hb,volumePoly_degree s,approximation_derivative ho hu hs hb⟩

end
end SharpPeriods.Transport
