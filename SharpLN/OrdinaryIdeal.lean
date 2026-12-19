module

public import SharpLN.OrdinaryGradient
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The ideal of equations vanishing to all trajectory orders

It is closed under the field derivation and contains every
polynomial combination of flat bracket coefficients. These
are algebraic identities, with no order bound assumed here.
-/

namespace SharpLN.Ordinary

open MvPolynomial PathPolynomial

noncomputable section

set_option autoImplicit false

variable {σ : Type*} [Fintype σ]

abbrev PolyField (σ : Type*) := σ → MvPolynomial σ ℝ

variable (V W Y : PolyField σ) (x : σ → ℝ) (p q : MvPolynomial σ ℝ)

@[simp] theorem diff_C (a : ℝ) : diff V (C a) = 0 := by simp [diff]

@[simp] theorem diff_zero : diff V 0 = 0 := by simp [diff]

theorem diff_sub : diff V (p-q) = diff V p - diff V q := by
  simp [diff, sub_mul, Finset.sum_sub_distrib]

theorem diff_C_mul (a : ℝ) : diff V (C a * p) = C a * diff V p := by
  rw [diff_mul, diff_C, zero_mul, zero_add]

def bracket (j : σ) := diff V (W j) - diff W (V j)

theorem diff_bracket : diff (bracket V W) p = diff V (diff W p) - diff W (diff V p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [diff_add, hp, hq]; ring
  | mul_X p j hp => simp only [diff_add, diff_mul, diff_X, hp, bracket]; ring

def Flat := ∀ n, eval x (PathPolynomial.test V p n) = 0

theorem test_next (n : ℕ) : PathPolynomial.test V (diff V p) n = PathPolynomial.test V p (n+1) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (diff V) ih

theorem test_add (n : ℕ) : PathPolynomial.test V (p+q) n =
    PathPolynomial.test V p n + PathPolynomial.test V q n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [PathPolynomial.test, ih, diff_add]

theorem test_zero (n : ℕ) : PathPolynomial.test V 0 n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [PathPolynomial.test, ih]

variable {V x p q}

theorem Flat.diff (h : Flat V x p) : Flat V x (PathPolynomial.diff V p) := by
  intro n
  rw [test_next]
  exact h _

theorem Flat.mul (h : Flat V x p) : Flat V x (q * p) := by
  intro n
  induction n generalizing p q with
  | zero => exact (map_mul (eval x) q p).trans (by rw [show eval x p = 0 from h 0, mul_zero])
  | succ n ih =>
    rw [← test_next, diff_mul, test_add, map_add, ih h, ih h.diff, add_zero]

def flatIdeal (V : PolyField σ) (x : σ → ℝ) : Ideal (MvPolynomial σ ℝ) where
  carrier := {p | Flat V x p}
  zero_mem' := fun n => by rw [test_zero, map_zero]
  add_mem' hp hq n := by rw [test_add, map_add, hp n, hq n, add_zero]
  smul_mem' _ _ h := h.mul

theorem flat_eval (h : p ∈ flatIdeal V x) : eval x p = 0 := h 0

theorem flat_diff (h : p ∈ flatIdeal V x) : diff V p ∈ flatIdeal V x := Flat.diff h

theorem flat_field (h : ∀ j, W j ∈ flatIdeal V x) : diff W p ∈ flatIdeal V x := by
  exact Submodule.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (h j)

theorem flat_bracket (h : ∀ j, bracket W V j ∈ flatIdeal V x) :
    diff W (diff V p) - diff V (diff W p) ∈ flatIdeal V x := by
  rw [← diff_bracket]
  exact flat_field _ h

end
end SharpLN.Ordinary
