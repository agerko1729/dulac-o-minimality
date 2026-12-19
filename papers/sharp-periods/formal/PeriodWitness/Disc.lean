module

public import PeriodWitness.Data

@[expose] public section

/-!
# Disc selection, pointwise inverse bounds and lift conditions
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Witness

open scoped BigOperators

open SharpLN.LN SharpPeriods.Boxes SharpPeriods.Logic SharpPeriods.AlgebraicChart MvPolynomial Horizontal Metric Set

variable {n a r j l : ℕ}

def boundedCoeffs {m : ℕ} (p : CPoly m) (T : ℝ) : Prop := ∀ e, ‖p.coeff e‖ ≤ T

namespace Source

variable (W : Source n a j) (G : Gauge n a r l) (V : Neighborhood n a)
  (e : Equiv.Perm (Fin n))

def target (z : Space n) : Space (n+a) :=
  Fin.append (fun i => W.u V.center i + (V.scale : ℂ) * z (e i)) 0

def coordinate (y : Space (n+a)) (i : Fin n) : ℂ :=
  (W.u y (e.symm i) - W.u V.center (e.symm i)) / V.scale

def selects (k : Fin (n+1)) : Prop :=
  V.center ∈ W.part V ∧ 0 < V.radius ∧ 0 < V.scale ∧
  (∀ i, (e i).val < k.val ↔ W.u V.center i = 0) ∧
  V.window ⊆ V.domain ∧
  (∀ y ∈ V.window, ∀ i, W.u V.center i ≠ 0 → W.u y i ≠ 0) ∧
  ∀ z ∈ polydisc n 32, ∃! y, y ∈ V.window ∧ evaluate W.eqs y = W.target V e z

def inverse (T : ℝ) : Prop :=
  ∀ (z : Space n) (y : Space (n+a)), (∀ i, ‖z i‖ ≤ 16) →
    y ∈ V.window → evaluate W.eqs y = W.target V e z →
      1 ≤ T * ‖(matrix W.eqs y).det‖ ∧ (∀ i t q, 1 ≤ T * ‖eval y (G.left i t q).den‖) ∧
      ∀ i, W.u V.center i ≠ 0 → 1 ≤ T * ‖W.u y i‖

def estimates (T : ℝ) : Prop :=
  (∀ i, boundedCoeffs (W.eqs i) T) ∧
  (∀ i t q, boundedCoeffs (G.left i t q).num T ∧ boundedCoeffs (G.left i t q).den T) ∧
  (∀ i, ‖V.center i‖ ≤ T) ∧ V.radius ≤ T ∧ V.scale ≤ T ∧ W.inverse G V e T

def coversAt (T : ℝ) (x : Space (n+a)) : Prop :=
  ∀ y ∈ ball x (1/T), y ∈ W.raw.good → y ∈ V.window ∧ W.coordinate V e y ∈ polydisc n (1/2)

def accepts (k : Fin (n+1)) (P : CPoly j) (C : Ordinary.Numerators j r)
    (T : ℝ) (x : Space (n+a)) : Prop :=
  W.valid G V P C ∧ W.dominant V ∧ W.selects V e k ∧ W.estimates G V e T ∧ W.coversAt V e T x

def lift (s : ℕ) (P : CPoly j) (C : Ordinary.Numerators j r) (T : ℝ) (x : Space (n+a)) : Prop :=
  x ∈ W.raw.good ∧ (∀ i, ‖x i‖ ≤ T) ∧
    ∃ (l : Fin (s+1)) (e : Equiv.Perm (Fin n)) (k : Fin (n+1))
      (G : Gauge n a r l) (V : Neighborhood n a), G.degree s ∧ W.accepts G V e k P C T x

end Source

end SharpPeriods.Witness
