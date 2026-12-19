module

public import PeriodLogic.Field
public import PeriodPacking.Raw
public import PeriodGeometry.PrincipalAction

@[expose] public section

/-!
# Finite-dimensional data of a logarithmic chart

Chart and gauge coefficients can range over all complex numbers.
Regularity, recovery and compatibility are pointwise conditions.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Witness

open scoped BigOperators

open SharpLN.LN SharpPeriods.Boxes SharpPeriods.Logic SharpPeriods.AlgebraicChart MvPolynomial Horizontal Metric Set

variable {n a j r l : ℕ}

structure Source (n a j : ℕ) where
  eqs : Fin (n+a) → CPoly (n+a)
  map : Fin j → Fraction (n+a)

structure Gauge (n a r l : ℕ) where
  rows : Fin l → Fin r → Fraction (n+a)
  left : Fin n → Fin l → Fin l → Fraction (n+a)
  recover : Rect r l

structure Neighborhood (n a : ℕ) where
  center : Space (n+a)
  outer : ℝ
  radius : ℝ
  scale : ℝ

variable (W : Source n a j) (G : Gauge n a r l) (V : Neighborhood n a)

def Source.raw : Packing.RawChart j := ⟨n,a,W.eqs,W.map⟩

def Neighborhood.domain := ball V.center V.outer

def Neighborhood.window := ball V.center V.radius

def Source.u (y : Space (n+a)) : Space n := fun i => evaluate W.eqs y (i.castAdd a)

def Source.part := {y | y ∈ V.domain ∧ ∀ i : Fin a, evaluate W.eqs y (i.natAdd n) = 0}

def Source.good := {y | y ∈ W.part V ∧ ∀ i, W.u y i ≠ 0}

def Source.rowDerivative (i : Fin n) (y : Space (n+a)) : Rect l r :=
  fun t q => logarithmic W.eqs (i.castAdd a) (G.rows t q) y

def Source.connection (P : CPoly j) (C : Ordinary.Numerators j r) (i : Fin n) (y : Space (n+a)) :
    Rect r r := fun t q => ∑ k, logarithmic W.eqs (i.castAdd a) (W.map k) y *
      (eval (point W.map y) (C k t q) / eval (point W.map y) P)

def Source.compatible (P : CPoly j) (C : Ordinary.Numerators j r) (y : Space (n+a)) :=
  ∀ i, W.rowDerivative G i y + values G.rows y * W.connection P C i y =
    values (G.left i) y * values G.rows y

def Source.valid (P : CPoly j) (C : Ordinary.Numerators j r) :=
  (∀ y ∈ V.domain, (matrix W.eqs y).det ≠ 0) ∧
  (∀ y ∈ W.part V, ∀ i t q, (G.left i t q).regular y) ∧
  ∀ y ∈ W.good V,
    (∀ i, (W.map i).regular y) ∧ eval (point W.map y) P ≠ 0 ∧
    (∀ t q, (G.rows t q).regular y) ∧ G.recover * values G.rows y = 1 ∧ W.compatible G P C y

/-- Every neighborhood of a good point maps onto a set with interior. -/
def Source.dominant : Prop :=
  ∀ y ∈ W.good V, ∀ ε : ℝ, 0 < ε → ∃ z : Space j, ∃ δ : ℝ, 0 < δ ∧
    ∀ w ∈ ball z δ, ∃ y' ∈ ball y ε, y' ∈ W.good V ∧ point W.map y' = w

def Source.degree (s : ℕ) : Prop :=
  (∀ i, (W.eqs i).totalDegree ≤ s) ∧ degreeBound W.map s

def Gauge.degree (s : ℕ) : Prop :=
  (∀ i, degreeBound (G.rows i) s) ∧ ∀ i t, degreeBound (G.left i t) s

end SharpPeriods.Witness
