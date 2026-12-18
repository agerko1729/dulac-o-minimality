import Short.Analytic
import Short.LanguageEnvelope
import AbelFormalization.WilkieSection4LiteralZeroInduction
import AbelFormalization.WilkieDirectTraceExactResidualPipeline

noncomputable section
open AbelFormalization Set Function
namespace Short
set_option autoImplicit false

/-- The general smooth-family criterion, stated with the full complement
envelope so that arbitrary first-order quantifiers may be introduced. -/
noncomputable def smoothEnvelope {G : (n : ℕ) → Set (RealEuclideanFunction n)}
    (hG : IsGeometricFunctionFamily G) (hs : IsEverywhereSmoothFunctionFamily G)
    (hd : IsCoordinateDerivativeClosedFunctionFamily G)
    (hz : IsZeroRegularFunctionFamily G) : ProjectedZeroComplementEnvelope G := by
  let h := hasUniformFiberFiniteness_of_standingFamilyHypotheses hG hs hd hz
  let input : SmoothFamilyInput G := ⟨hG, hs, hd⟩
  exact projectedZeroComplementEnvelope_of_directTrace_projection_and_towers hG hs h
    (input.charbonnelSardianProjectionConstructorInput_of_category h)
    (charbonnelBoundedProjectionCoherentEnrichedCellCoverTowerAssembly_of_literalZeroInduction
      hG hs h)

/-- The finiteness theorem for restricted base systems suffices for the
full expansion, including all restricted analytic functions. -/
theorem oMinimal_of_regularZeros {A : ℝ → ℝ}
    (hA : AnalyticOnNhd ℝ A Set.univ) (hinj : Injective A)
    (heq : ∀ x, A (Real.exp x) = A x + 1)
    (hbase : ∀ m, RestrictedBaseRegularZeroFiniteForRepresentativeCount A m) :
    Short.OMinimal A := by
  have ht : AnalyticOnNhd ℝ A (Ioi 0) := hA.mono (Set.subset_univ _)
  exact oMinimal_of_envelope hinj heq
    (smoothEnvelope (analyticFamily_geometric A) (analyticFamily_smooth ht)
      (analyticFamily_derivative ht) (analyticFamily_zeroRegular ht hbase))

end Short
