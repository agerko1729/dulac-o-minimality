module

public import PeriodCycles.Theorem

@[expose] public section

/-!
# Regularized sign moments on the standard simplex
-/

namespace SharpPeriods.Converse

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

open SharpLN.LN SharpLN.Filtration MeasureTheory Boxes Cycles MvPolynomial

/-- First-order definability over real parameters in the generated expansion. -/
abbrev Def {n : ℕ} (L : Assignment) (S : Set (RealSpace n)) :=
  (univ : Set ℝ).Definable (Language.language L) S

def reg (δ x : ℝ) := x / Real.sqrt (δ^2+x^2)

def damp {n : ℕ} (δ : ℝ) (x : RealSpace n) :=
  ∏ i : Fin (n+1), reg δ (Real.sqrt (bary x i))

variable {k n q : ℕ}

def sample (p : Fin q → RPoly (k+n)) (t : RealSpace k) (δ : ℝ) (x : RealSpace n) : RealSpace q :=
  fun i => reg δ (eval (Fin.append t x) (p i))

def moment (p : Fin q → RPoly (k+n)) (H : RPoly q) (z : RealSpace (k+1)) : ℝ :=
  ∫ x in simplex n, damp (z (Fin.last k)) x * eval (sample p (Fin.init z) (z (Fin.last k)) x) H

/-- The family needed from smooth affine periods. The factor on barycentric
coordinates accounts for the signed sum over the sphere's orthants. -/
def Primitive (L : Assignment) : Prop :=
  ∀ (k n q : ℕ), 0 < n → ∀ (p : Fin q → RPoly (k+n)) (H : RPoly q),
    Def L (Volumes.graph (Volumes.radii k) (moment p H))

end
end SharpPeriods.Converse
