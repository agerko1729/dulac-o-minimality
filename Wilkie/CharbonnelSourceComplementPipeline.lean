/-
Adapted from Artem Chernikov's abel-formalization (Apache-2.0).
Modified for the general complement criterion and Lean 4.35.0.
See Wilkie/NOTICE.md for the revision and changes.
-/
module

public import Wilkie.CharbonnelClosedBoundaryCellAssembly
public import Wilkie.CharbonnelSourceStageIntegerAffineTrace
public import Wilkie.Wilkie27CriticalValues
public import Wilkie.MaxwellSection5Smoothness
public import Wilkie.ProjectedZeroComplementCriterion

@[expose] public section

/-!
# Source-shaped endpoint for the complement theorem

This module assembles the strongest source-shaped reduction currently proved.
The finite locally closed decomposition used by the older pipeline is replaced
by Maxwell's family-level meagre-selection step.  Wilkie's critical-value
selection argument now constructs the positive-projection Sardian step from
the same Theorems 2.1 and 2.2 produced by the source pipeline.  The strongest
endpoint therefore has four genuine source obligations: uniform fiber
finiteness, meagre selection, the section 5 analytic step, and the remaining
higher-dimensional compatible-cell-cover induction.  The unary cell base and
the finite-cover/WS6 assembly are theorems, as are both Sardian branches.
-/

noncomputable section

open Set

namespace Wilkie

set_option autoImplicit false

/-- Maxwell selection and the analytic section 5 successor give exactly the
trace-tameness package consumed by Sardian boundary descent. -/
theorem
    literalZeroSet_charbonnelClosure_approximationTraceTameness_of_meagreSelection_and_analyticStep
    {G : (n : ℕ) → Set (RealEuclideanFunction n)}
    (hG : IsGeometricFunctionFamily G)
    (hsmooth : IsEverywhereSmoothFunctionFamily G)
    (hUFF : HasUniformFiberFiniteness G)
    (hselection : HasMaxwellMeagreClosureComponentSelection
      (charbonnelClosure (literalZeroSetFamily G)))
    (hanalytic : CharbonnelSection5AnalyticStep
      (charbonnelClosure (literalZeroSetFamily G))) :
    CharbonnelApproximationTraceTameness
      (charbonnelClosure (literalZeroSetFamily G)) := by
  have hmem : CharbonnelSection5TraceMembership
      (charbonnelClosure (literalZeroSetFamily G)) :=
    literalZeroSet_charbonnelClosure_section5TraceMembership hG hsmooth
  obtain ⟨h21, h22⟩ :=
    literalZeroSet_charbonnelTheorems21And22_of_meagreSelection_and_analyticStep
      hG hsmooth hUFF hselection hanalytic
  exact literalZeroSet_charbonnelClosure_traceTameness hG hsmooth
    (charbonnelApproximationTraceSmallness_of_theorems21_22
      hmem h21 h22)

/-- The exact five remaining source obligations construct the concrete all-arity
projected-zero complement envelope; no external complement principle or
Maxwell smoothness package is assumed. -/
noncomputable def projectedZeroComplementEnvelope_of_charbonnelSourceSteps
    {G : (n : ℕ) → Set (RealEuclideanFunction n)}
    (hG : IsGeometricFunctionFamily G)
    (hsmooth : IsEverywhereSmoothFunctionFamily G)
    (hUFF : HasUniformFiberFiniteness G)
    (hselection : HasMaxwellMeagreClosureComponentSelection
      (charbonnelClosure (literalZeroSetFamily G)))
    (hanalytic : CharbonnelSection5AnalyticStep
      (charbonnelClosure (literalZeroSetFamily G)))
    (hprojection : CharbonnelSardianProjectionConstructorInput G)
    (hcell : CharbonnelClosedBoundaryComplementAssembly G) :
    ProjectedZeroComplementEnvelope G := by
  have htrace : CharbonnelApproximationTraceTameness
      (charbonnelClosure (literalZeroSetFamily G)) :=
    literalZeroSet_charbonnelClosure_approximationTraceTameness_of_meagreSelection_and_analyticStep
      hG hsmooth hUFF hselection hanalytic
  have hsardian : CharbonnelSardianApproximationRankStep G :=
    charbonnelSardianApproximationRankStep_of_projection
      hG hsmooth hprojection
  apply
    projectedZeroComplementEnvelope_of_literalZeroSet_charbonnelClosure_compl
      hG hsmooth hUFF
  exact hcell
    (literalZeroSet_charbonnelClosure_closedBoundaryCarrierProperty
      hG htrace hsardian)

/-- Source endpoint with the former abstract cell-assembly premise replaced by
the exact remaining higher-dimensional compatible-cell-cover construction.
The unary base, finite-cover union, and WS6 closed-lift passage are discharged
by `CharbonnelClosedBoundaryCellAssembly`. -/
noncomputable def
    projectedZeroComplementEnvelope_of_charbonnelSourceSteps_and_cellCovers
    {G : (n : ℕ) → Set (RealEuclideanFunction n)}
    (hG : IsGeometricFunctionFamily G)
    (hsmooth : IsEverywhereSmoothFunctionFamily G)
    (hUFF : HasUniformFiberFiniteness G)
    (hselection : HasMaxwellMeagreClosureComponentSelection
      (charbonnelClosure (literalZeroSetFamily G)))
    (hanalytic : CharbonnelSection5AnalyticStep
      (charbonnelClosure (literalZeroSetFamily G)))
    (hprojection : CharbonnelSardianProjectionConstructorInput G)
    (hcells : CharbonnelClosedBoundaryCellCoverAssembly G) :
    ProjectedZeroComplementEnvelope G :=
  projectedZeroComplementEnvelope_of_charbonnelSourceSteps
    hG hsmooth hUFF hselection hanalytic hprojection
      (charbonnelClosedBoundaryComplementAssembly_of_cellCovers
        hG hsmooth hUFF hcells)

end Wilkie
