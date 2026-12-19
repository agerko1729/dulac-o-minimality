module

public import PeriodGeometry.ChartFlat

@[expose] public section

/-!
# An arithmetic model with nilpotent coordinate curvatures

The model is a finitely generated subring of the
ordinary function field, closed under coordinate
differentiation. For all sufficiently large primes, a
multiple of the prime in each derivative order kills
all standard rows modulo that prime.
-/

noncomputable section

set_option autoImplicit false

open Set Filter SharpLN.LN SharpPeriods.Boxes SharpPeriods.Lattice SharpPeriods.AlgebraicChart

namespace SharpPeriods.Horizontal.Principal

variable {n r : ℕ}

structure NilModel (P : CPoly n) (C : Ordinary.Numerators n r) where
  S : Subring (FunctionField n)
  fg : ∃ s : Finset (FunctionField n), Subring.closure (s : Set _) = S
  stable : ∀ i : Fin n, MapsTo (ordinary.diff i) S S
  matrix : ∀ i a b, rationalMatrix P C i a b ∈ S
  nil : ∀ᶠ p : ℕ in atTop, Nat.Prime p → ∀ i, ∃ k : ℕ, ∀ a b : Fin r, ∃ x ∈ S,
    ((ordinary.row (rationalMatrix P C) i)^[p*k] (Pi.single a 1)) b = (p : FunctionField n) * x

end SharpPeriods.Horizontal.Principal