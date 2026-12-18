# Source attribution

This project incorporates the supporting proof library from Artem Chernikov's
[*A transexponential o-minimal structure*](https://github.com/archernikov/abel-formalization/tree/acf1a5a138aa966e1380e4af3100e6c286d00fe6),
revision `acf1a5a138aa966e1380e4af3100e6c286d00fe6`, distributed under [Apache 2.0](LICENSE).
The public [challenge](https://github.com/archernikov/abel-formalization/blob/acf1a5a138aa966e1380e4af3100e6c286d00fe6/Challenge.lean)
and [solution](https://github.com/archernikov/abel-formalization/blob/acf1a5a138aa966e1380e4af3100e6c286d00fe6/Solution.lean)
describe the upstream result for the shifted exponential. The theorem in this
project uses the ordinary exponential and includes all restricted analytic
functions.

Of the 568 modules in `AbelFormalization`, 515
have the same source as that revision, ignoring line endings. The following
51 files have been modified. Changes include the ordinary exponential
and its logarithm, hypotheses for finite inverse iterates, adaptations
of derivative and interpolation estimates, retaining only the applicable
criteria, and API changes for Lean and Mathlib 4.35.0.

- [Analytic.lean](AbelFormalization/Analytic.lean)
- [Basic.lean](AbelFormalization/Basic.lean)
- [CentralBounds.lean](AbelFormalization/CentralBounds.lean)
- [CentralIdentity.lean](AbelFormalization/CentralIdentity.lean)
- [CentralJet.lean](AbelFormalization/CentralJet.lean)
- [CharbonnelBoundedSourceComplementPipeline.lean](AbelFormalization/CharbonnelBoundedSourceComplementPipeline.lean)
- [CharbonnelSardianEmptyInterior.lean](AbelFormalization/CharbonnelSardianEmptyInterior.lean)
- [CharbonnelSardianProjectionBoundaryLocalization.lean](AbelFormalization/CharbonnelSardianProjectionBoundaryLocalization.lean)
- [CharbonnelSardianProjectionCase2Bridge.lean](AbelFormalization/CharbonnelSardianProjectionCase2Bridge.lean)
- [CharbonnelSardianProjectionCategory.lean](AbelFormalization/CharbonnelSardianProjectionCategory.lean)
- [CharbonnelSardianProjectionCriticalValues.lean](AbelFormalization/CharbonnelSardianProjectionCriticalValues.lean)
- [CharbonnelSardianProjectionLocalAssembly.lean](AbelFormalization/CharbonnelSardianProjectionLocalAssembly.lean)
- [CharbonnelSardianProjectionMorseSardReduction.lean](AbelFormalization/CharbonnelSardianProjectionMorseSardReduction.lean)
- [CharbonnelSardianProjectionOneCoordinate.lean](AbelFormalization/CharbonnelSardianProjectionOneCoordinate.lean)
- [CharbonnelSardianProjectionRadialEscapeDichotomy.lean](AbelFormalization/CharbonnelSardianProjectionRadialEscapeDichotomy.lean)
- [CharbonnelSourceComplementPipeline.lean](AbelFormalization/CharbonnelSourceComplementPipeline.lean)
- [CharbonnelSourceEnrichedCellPipeline.lean](AbelFormalization/CharbonnelSourceEnrichedCellPipeline.lean)
- [ComplexEstimates.lean](AbelFormalization/ComplexEstimates.lean)
- [ComplexLog.lean](AbelFormalization/ComplexLog.lean)
- [ComplexLogIterates.lean](AbelFormalization/ComplexLogIterates.lean)
- [DerivativeBounds.lean](AbelFormalization/DerivativeBounds.lean)
- [FixedIterateShift.lean](AbelFormalization/FixedIterateShift.lean)
- [HermiteLemma.lean](AbelFormalization/HermiteLemma.lean)
- [Inverse.lean](AbelFormalization/Inverse.lean)
- [LionUniformFiberFinitenessTheorem.lean](AbelFormalization/LionUniformFiberFinitenessTheorem.lean)
- [LowerDerivativeBounds.lean](AbelFormalization/LowerDerivativeBounds.lean)
- [MorseSardNonflatHypersurface.lean](AbelFormalization/MorseSardNonflatHypersurface.lean)
- [Orbit.lean](AbelFormalization/Orbit.lean)
- [OrbitBounds.lean](AbelFormalization/OrbitBounds.lean)
- [PaperRankClusterCurrying.lean](AbelFormalization/PaperRankClusterCurrying.lean)
- [PaperRankFlatHermiteReindexing.lean](AbelFormalization/PaperRankFlatHermiteReindexing.lean)
- [ProjectedZeroDefinabilityBridge.lean](AbelFormalization/ProjectedZeroDefinabilityBridge.lean)
- [RestrictedAllUnboundedPairPullbackSequence.lean](AbelFormalization/RestrictedAllUnboundedPairPullbackSequence.lean)
- [RestrictedBasePaperRankElimination.lean](AbelFormalization/RestrictedBasePaperRankElimination.lean)
- [RestrictedFixedIterateShift.lean](AbelFormalization/RestrictedFixedIterateShift.lean)
- [RestrictedHermiteJetBlockification.lean](AbelFormalization/RestrictedHermiteJetBlockification.lean)
- [RestrictedPairMergeCoordinates.lean](AbelFormalization/RestrictedPairMergeCoordinates.lean)
- [RestrictedPairMergeExceptionalGraphSequence.lean](AbelFormalization/RestrictedPairMergeExceptionalGraphSequence.lean)
- [RestrictedPairMergeExceptionalJetGraphLift.lean](AbelFormalization/RestrictedPairMergeExceptionalJetGraphLift.lean)
- [RestrictedPairMergeExpressionPullback.lean](AbelFormalization/RestrictedPairMergeExpressionPullback.lean)
- [RestrictedPairMergeLowerCountContradiction.lean](AbelFormalization/RestrictedPairMergeLowerCountContradiction.lean)
- [RestrictedPairMergeSequenceTransport.lean](AbelFormalization/RestrictedPairMergeSequenceTransport.lean)
- [Stirling.lean](AbelFormalization/Stirling.lean)
- [Wilkie27CriticalValues.lean](AbelFormalization/Wilkie27CriticalValues.lean)
- [WilkieCase2AbelConditional.lean](AbelFormalization/WilkieCase2AbelConditional.lean)
- [WilkieCase2AbelMaxwellReduction.lean](AbelFormalization/WilkieCase2AbelMaxwellReduction.lean)
- [WilkieCase2AutomaticMaxwell.lean](AbelFormalization/WilkieCase2AutomaticMaxwell.lean)
- [WilkieCase2ReachableExceptionalMembership.lean](AbelFormalization/WilkieCase2ReachableExceptionalMembership.lean)
- [WilkieDirectTraceExactResidualPipeline.lean](AbelFormalization/WilkieDirectTraceExactResidualPipeline.lean)
- [WilkieProjectionCoherentCellCoverTower.lean](AbelFormalization/WilkieProjectionCoherentCellCoverTower.lean)
- [WilkieSection4LiteralZeroInduction.lean](AbelFormalization/WilkieSection4LiteralZeroInduction.lean)

## Additional files in the proof library

- [ComplexRelativeLog.lean](AbelFormalization/ComplexRelativeLog.lean)
- [ExpLogDomain.lean](AbelFormalization/ExpLogDomain.lean)

## Local proof

The modules under `Short` supply the descent, real statements, graph
and function interpretations, extensions of the imported analysis,
analytic seed, and Kneser application. Some reuse formulas and
arguments from upstream as indicated in those files. In particular the
Lie elimination is an application of the original algebraic formalization
to a principal ideal. [PROOF.md](PROOF.md) identifies the main dependencies.
