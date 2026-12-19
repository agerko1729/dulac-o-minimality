module

public import PeriodHeight.Good
public import PeriodConnection.Directions

@[expose] public section

/-!
# The universal matrix on monomial Euler fields

Each column is the image of a monomial multiple of a single
Euler field or label rate. Its entries are homogeneous linear
polynomials with integer coefficients.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Height

open scoped BigOperators

open SharpPeriods.Connection Finset MvPolynomial

variable {m d q n : ℕ}

abbrev Column (m d q : ℕ) := Axis m q × Power m (excess m d q)

def weight (a : Axis m q) (i : Fin q) (e : Fin m →₀ ℕ) : ℕ :=
  match a with
  | .inl j => e j
  | .inr j => if i = j then 1 else 0

theorem power_le (e : Power m d) (i : Fin m) : e.val i ≤ d :=
  (Finsupp.le_degree _ _).trans e.prop

theorem weight_le (a : Axis m q) (i : Fin q) (e : Power m d) : weight a i e.val ≤ d+1 := by
  cases a with
  | inl j => exact (power_le e j).trans (Nat.le_succ d)
  | inr j => change (if i = j then 1 else 0) ≤ _; split <;> omega

theorem column_sum (s : Coeffs m d q) (a : Axis m q) (i : Fin q) :
    columns (poly s) a i = ∑ e : Power m d, monomial e.val ((weight a i e.val : ℝ)*s i e) := by
  cases a with
  | inl j => simp [columns, weight, poly, map_sum, delta_monomial, smul_monomial]
  | inr j =>
    by_cases h : i = j
    · subst i; simp [columns, basis, weight, poly]
    · simp [columns, basis, weight, h]

variable (f : Slot m d q → Fin n)

def table : Matrix (Key m d q) (Column m d q) (Poly n) :=
  Matrix.of fun i a => ∑ e : Power m d, if a.2.val + e.val = i.2.val
    then C (weight a.1 i.1 e.val : ℝ) * X (f (i.1,e)) else 0

def entryCap (m d : ℕ) := (d+1)^m * (d+1)

theorem table_good (i : Key m d q) (a : Column m d q) :
    Good (table f i a) 1 (entryCap m d) := by
  have hh (e : Power m d) :
      Good (C (weight a.1 i.1 e.val : ℝ) * X (f (i.1,e))) 1 (d+1) := by
    have h := (Good.num (n := n) (weight a.1 i.1 e.val)).mul (Good.coord (f (i.1,e)))
    rw [Nat.zero_add, mul_one] at h
    exact h.mono le_rfl (weight_le ..)
  refine (Good.sum univ (fun e _ => Good.indicator _ (hh e))).mono le_rfl ?_
  exact Nat.mul_le_mul_right _ (powers_le ..)

theorem table_eval (x : Flat.Point n) (i : Key m d q) (a : Column m d q) :
    eval x (table f i a) = (mon a.2 * columns (poly (read f x)) a.1 i.1).coeff i.2.val := by
  simp only [table, Matrix.of_apply, map_sum, column_sum, mon, Finset.mul_sum, coeff_sum,
    monomial_mul_monomial, one_mul, coeff_monomial, Connection.read]
  refine Finset.sum_congr rfl fun e _ => ?_
  split <;> simp_all

end SharpPeriods.Height
