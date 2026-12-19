module

public import PeriodGeometry.Scale

@[expose] public section

/-!
# First-order size and inverse estimates on an implicit disc
-/

namespace SharpPeriods.Packing

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

open SharpLN.LN Boxes AlgebraicChart Horizontal

variable {n a j r l T : ℕ}

/-- Degree and individual coefficient bounds, with no coefficient
one-norm in the hypotheses. -/
def CoeffBound (q : CPoly n) (T : ℕ) : Prop :=
  q.totalDegree ≤ T ∧ ∀ s, ‖q.coeff s‖ ≤ T

/-- Bounds checked by point evaluations on the lifted closed polydisc.
Only points in the ball satisfying the selector equations occur. -/
structure Estimates {A : Affine n a} {B : Ordinary j r} (P : A.Model B l) (D : A.Disc) (T : ℕ) : Prop where
  pos : 0 < T
  dim : n ≤ T
  aux : a ≤ T
  rows : l ≤ T
  equations : ∀ i, CoeffBound (A.eqs i) T
  num : ∀ i t q, CoeffBound (P.left i t q).num T
  den : ∀ i t q, CoeffBound (P.left i t q).den T
  center : ∀ i, ‖D.center i‖ ≤ T
  radius : D.R ≤ T
  scale : D.ρ ≤ T
  inverse : ∀ (z : Space n) (y : Space (n+a)), (∀ i, ‖z i‖ ≤ 16) →
    y ∈ Metric.ball D.center D.R → evaluate A.eqs y = evaluate (A.targets D.center D.ρ D.order) z →
      1 ≤ T * ‖(matrix A.eqs y).det‖ ∧
      (∀ i t q, 1 ≤ T * ‖MvPolynomial.eval y (P.left i t q).den‖) ∧
      ∀ i, A.u D.center i ≠ 0 → 1 ≤ T * ‖A.u y i‖

/-- The fixed polynomial and rational data of one source label. -/
structure RawChart (j : ℕ) where
  n : ℕ
  a : ℕ
  eqs : Fin (n+a) → CPoly (n+a)
  map : Fin j → Fraction (n+a)

namespace RawChart

variable (W : RawChart j)

def good := {y | (∀ i : Fin W.a, evaluate W.eqs y (i.natAdd W.n) = 0) ∧
  ∀ i : Fin W.n, evaluate W.eqs y (i.castAdd W.a) ≠ 0}

structure Window (B : Ordinary j r) where
  l : ℕ
  A : Affine W.n W.a
  P : A.Model B l
  D : A.Disc
  eqs : A.eqs = W.eqs
  map : P.map = W.map
  circles : P.Circles

def half {n a : ℕ} {A : Affine n a} (D : A.Disc) :=
  Metric.ball D.center D.R ∩ D.coordinate ⁻¹' polydisc n (1/2)

def GoodLift (B : Ordinary j r) (T : ℕ) (y : Space (W.n+W.a)) :=
  y ∈ W.good ∧ (∀ i, ‖y i‖ ≤ T) ∧ ∃ v : W.Window B, Estimates v.P v.D T ∧
    Metric.ball y (1/(T:ℝ)) ∩ W.good ⊆ half v.D

end RawChart

/-- Use all labels that have good lifts, including when others are empty. -/
def Covers {t : ℕ} (W : Fin t → RawChart j) (B : Ordinary j r) (T : ℕ) :=
  ∀ x ∈ B.base, ∃ (i : Fin t) (y : Space ((W i).n+(W i).a)),
    (W i).GoodLift B T y ∧ point (W i).map y = x

end
end SharpPeriods.Packing
