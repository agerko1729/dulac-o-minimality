/-
Adapted from Artem Chernikov's abel-formalization (Apache-2.0).
Modified for the general complement criterion and Lean 4.35.0.
See Wilkie/NOTICE.md for the revision and changes.
-/
module

public import Wilkie.CharbonnelSourceComplementPipeline
public import Wilkie.WilkieBoundedComplementAssembly

@[expose] public section

/-!
# Source complement pipeline through Wilkie's bounded coordinates

This module replaces the older global closed-lift cell-cover premise by the
smaller relative decomposition requested after transporting the visible
projection to the open cube.  The semialgebraic bounded-coordinate map,
relative finite-union argument, and pullback to the original coordinates are
all proved in the imported assembly module.
-/

noncomputable section

namespace Wilkie

set_option autoImplicit false

/-- The source steps produce the projected-zero complement envelope from
cube-relative compatible covers of bounded projected closed lifts. -/
noncomputable def
    projectedZeroComplementEnvelope_of_charbonnelSourceSteps_and_boundedCellCovers
    {G : (n : ℕ) → Set (RealEuclideanFunction n)}
    (hG : IsGeometricFunctionFamily G)
    (hsmooth : IsEverywhereSmoothFunctionFamily G)
    (hUFF : HasUniformFiberFiniteness G)
    (hselection : HasMaxwellMeagreClosureComponentSelection
      (charbonnelClosure (literalZeroSetFamily G)))
    (hanalytic : CharbonnelSection5AnalyticStep
      (charbonnelClosure (literalZeroSetFamily G)))
    (hprojection : CharbonnelSardianProjectionConstructorInput G)
    (hcells : CharbonnelBoundedClosedBoundaryCellCoverAssembly G) :
    ProjectedZeroComplementEnvelope G :=
  projectedZeroComplementEnvelope_of_charbonnelSourceSteps
    hG hsmooth hUFF hselection hanalytic hprojection
      (charbonnelClosedBoundaryComplementAssembly_of_boundedCellCovers
        hG hsmooth hUFF hcells)

end Wilkie
