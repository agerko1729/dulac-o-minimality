/-
Adapted from Artem Chernikov's abel-formalization (Apache-2.0).
Modified for the general complement criterion and Lean 4.35.0.
See Wilkie/NOTICE.md for the revision and changes.
-/
module

public import Mathlib.Data.Real.Basic

@[expose] public section

namespace Wilkie
/-- The pieces allowed in a unary o-minimal decomposition. Endpoints of closed
or half-closed intervals can be represented by separate point pieces. -/
inductive UnaryPiece
  | point (a : ℝ)
  | bounded (a b : ℝ)
  | leftRay (b : ℝ)
  | rightRay (a : ℝ)
  | whole

/-- The real set represented by one piece. -/
def UnaryPiece.carrier : UnaryPiece → Set ℝ
  | .point a => {a}
  | .bounded a b => Set.Ioo a b
  | .leftRay b => Set.Iio b
  | .rightRay a => Set.Ioi a
  | .whole => Set.univ

end Wilkie
