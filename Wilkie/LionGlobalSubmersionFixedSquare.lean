/-
Adapted from Artem Chernikov's abel-formalization (Apache-2.0).
Modified for the general complement criterion and Lean 4.35.0.
See Wilkie/NOTICE.md for the revision and changes.
-/
module

public import Wilkie.CharbonnelDescriptionAlgebra

@[expose] public section

/-!
# A fixed square encoding for globally submersive family maps

This file implements the part of Lion's fixed-square reduction that is
available for a rectangular map whose derivative is surjective everywhere.
The one square map records a squared-distance center in its target, so it is
independent of the original fiber target.  A center may still be selected
separately for each fiber.

This does not treat singular fibers.  Extending the construction through a
finite rank-stratum reduction, with one fixed family map and one uniform
bound, remains a separate obligation.
-/

noncomputable section

open Set Function
open scoped BigOperators ContDiff

namespace Wilkie

set_option autoImplicit false

/-! ## Flattening a parameter-recording square map -/

/-- Concatenation as a continuous linear equivalence. -/
def realEuclideanAppendContinuousLinearEquiv (n m : ℕ) :
    (RealEuclidean n × RealEuclidean m) ≃L[ℝ] RealEuclidean (n + m) :=
  (realEuclideanAppendLinearEquiv n m).toContinuousLinearEquiv

@[simp]
theorem realEuclideanAppendContinuousLinearEquiv_apply
    {n m : ℕ} (p : RealEuclidean n × RealEuclidean m) :
    realEuclideanAppendContinuousLinearEquiv n m p =
      realEuclideanAppend p.1 p.2 :=
  rfl

@[simp]
theorem realEuclideanAppendContinuousLinearEquiv_symm_apply
    {n m : ℕ} (v : RealEuclidean (n + m)) :
    (realEuclideanAppendContinuousLinearEquiv n m).symm v =
      (realEuclideanTakeLeft v, realEuclideanTakeRight v) :=
  rfl

end Wilkie
