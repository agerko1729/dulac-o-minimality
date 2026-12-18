-- Adapted from Chernikov, acf1a5a (Apache 2.0), for ordinary exp and Lean 4.35.
import AbelFormalization.CharbonnelPositiveZeroTraceCategory
import AbelFormalization.CharbonnelSardianProjectionCategory
import AbelFormalization.CharbonnelSardianRankConstructorReduction
import AbelFormalization.WilkieProjectionCoherentCellCoverTower
import AbelFormalization.LionUniformFiberFinitenessTheorem
import AbelFormalization.ProjectedZeroComplementCriterion

/-!
# Main theorem after direct trace smallness

The category proof of positive-zero-trace smallness removes the Charbonnel
section 5 analytic and localization premises from the complement pipeline.
Lion supplies uniform fiber finiteness.  The exact remaining inputs are the
Sardian projection constructor and the bounded projection-coherent Section 4
tower.
-/

noncomputable section

namespace AbelFormalization

set_option autoImplicit false

/-- Direct trace tameness, a Sardian projection constructor, and the bounded
Section 4 tower construct the projected-zero complement envelope. -/
noncomputable def
    projectedZeroComplementEnvelope_of_directTrace_projection_and_towers
    {G : (d : ℕ) → Set (RealEuclideanFunction d)}
    (hG : IsGeometricFunctionFamily G)
    (hsmooth : IsEverywhereSmoothFunctionFamily G)
    (hUFF : HasUniformFiberFiniteness G)
    (hprojection : CharbonnelSardianProjectionConstructorInput G)
    (htowers :
      CharbonnelBoundedProjectionCoherentEnrichedCellCoverTowerAssembly G) :
    ProjectedZeroComplementEnvelope G := by
  have htrace : CharbonnelApproximationTraceTameness
      (charbonnelClosure (literalZeroSetFamily G)) :=
    literalZeroSet_charbonnelClosure_approximationTraceTameness
      hG hsmooth hUFF
  have hsardian : CharbonnelSardianApproximationRankStep G :=
    charbonnelSardianApproximationRankStep_of_projection
      hG hsmooth hprojection
  have hcell : CharbonnelClosedBoundaryComplementAssembly G :=
    charbonnelClosedBoundaryComplementAssembly_of_boundedProjectionCoherentTowers
      hG hsmooth hUFF htowers
  apply
    projectedZeroComplementEnvelope_of_literalZeroSet_charbonnelClosure_compl
      hG hsmooth hUFF
  exact hcell
    (literalZeroSet_charbonnelClosure_closedBoundaryCarrierProperty
      hG htrace hsardian)

end AbelFormalization
