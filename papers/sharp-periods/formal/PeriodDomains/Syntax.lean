module

public import PeriodDomains.Signs

@[expose] public section

/-!
# A sign family from a bounded polynomial syntax tree

The template syntax of §1.1 bounds the number of nodes and
the exponents. Here a real constant can occupy a single node.
This allows arbitrary coefficients without increasing the bound.
-/

set_option autoImplicit false

noncomputable section

open Set MvPolynomial SharpLN SharpLN.LN
open SharpLN.SmoothSA (Pol)

namespace SharpPeriods.Boxes

variable {n N : ℕ}

inductive PolynomialTree (n : ℕ) where
  | const (c : ℝ)
  | var (i : Fin n)
  | neg (p : PolynomialTree n)
  | add (p q : PolynomialTree n)
  | sub (p q : PolynomialTree n)
  | mul (p q : PolynomialTree n)
  | pow (p : PolynomialTree n) (e : ℕ)

namespace PolynomialTree

def poly : PolynomialTree n → Pol n
  | .const c => C c
  | .var i => X i
  | .neg p => -p.poly
  | .add p q => p.poly + q.poly
  | .sub p q => p.poly - q.poly
  | .mul p q => p.poly * q.poly
  | .pow p e => p.poly^e

def nodes : PolynomialTree n → ℕ
  | .const _ | .var _ => 1
  | .neg p | .pow p _ => p.nodes + 1
  | .add p q | .sub p q | .mul p q => p.nodes + q.nodes + 1

def exponent : PolynomialTree n → ℕ
  | .const _ | .var _ => 0
  | .neg p => p.exponent
  | .pow p e => max p.exponent e
  | .add p q | .sub p q | .mul p q => max p.exponent q.exponent

private theorem binary (i j N : ℕ) : (N+2)^i + (N+2)^j ≤ (N+2)^(i+j+1) := by
  have hi : (N+2)^i ≤ (N+2)^(i+j) := Nat.pow_le_pow_right (by omega) (by omega)
  have hj : (N+2)^j ≤ (N+2)^(i+j) := Nat.pow_le_pow_right (by omega) (by omega)
  rw [pow_succ]
  have := Nat.mul_le_mul_left ((N+2)^(i+j)) (show 2 ≤ N+2 by omega)
  omega

theorem degree (p : PolynomialTree n) (hp : p.exponent ≤ N) :
    p.poly.totalDegree ≤ (N+2)^p.nodes := by
  induction p with
  | const => simp [poly]
  | var => simp [poly, nodes]
  | neg p ih =>
    simp only [poly, totalDegree_neg, nodes]
    exact (ih hp).trans (Nat.pow_le_pow_right (by omega) (by omega))
  | pow p e ih =>
    obtain ⟨hm, he⟩ := max_le_iff.mp hp
    calc
      _ ≤ e * p.poly.totalDegree := totalDegree_pow _ _
      _ ≤ (N+2) * (N+2)^p.nodes := Nat.mul_le_mul (by omega) (ih hm)
      _ = _ := (pow_succ' _ _).symm
  | add p q ih ih' =>
    obtain ⟨hm, he⟩ := max_le_iff.mp hp
    exact (totalDegree_add _ _).trans ((max_le_add_of_nonneg (Nat.zero_le _) (Nat.zero_le _)).trans
      ((Nat.add_le_add (ih hm) (ih' he)).trans (binary _ _ _)))
  | sub p q ih ih' =>
    obtain ⟨hm, he⟩ := max_le_iff.mp hp
    exact (totalDegree_sub _ _).trans ((max_le_add_of_nonneg (Nat.zero_le _) (Nat.zero_le _)).trans
      ((Nat.add_le_add (ih hm) (ih' he)).trans (binary _ _ _)))
  | mul p q ih ih' =>
    obtain ⟨hm, he⟩ := max_le_iff.mp hp
    exact (totalDegree_mul _ _).trans ((Nat.add_le_add (ih hm) (ih' he)).trans (binary _ _ _))

end PolynomialTree

/-- The number of distinct template polynomials, the number
of nodes in each one, and each exponent are bounded by N. -/
def TemplateBound (X : Set (RealSpace n)) (N : ℕ) : Prop :=
  ∃ s : Finset (Pol n), s.card ≤ N ∧ Invariant s X ∧
    ∀ p ∈ s, ∃ t : PolynomialTree n, t.nodes ≤ N ∧ t.exponent ≤ N ∧ t.poly = p

theorem TemplateBound.signBudget {X : Set (RealSpace n)} (h : TemplateBound X N) :
    FiberDescent.SignBudget id X ((N+2)^N) := by
  obtain ⟨s, hc, hi, hs⟩ := h
  have hb := Presentation.Arity.index_le_power (show 2 ≤ N+2 by omega) N
  refine ⟨s, by omega, fun p hp => ?_, hi⟩
  obtain ⟨t, hn, he, rfl⟩ := hs p hp
  exact (t.degree he).trans (Nat.pow_le_pow_right (by omega) hn)

end SharpPeriods.Boxes
