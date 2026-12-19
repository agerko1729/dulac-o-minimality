module

public import PeriodConnection.Euler
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

@[expose] public section

/-!
# Polynomial matrices for rational linear systems

A common denominator is kept throughout a reduction. Matrix
degree is the largest total degree of an entry.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Flat

open scoped BigOperators

open SharpPeriods.Connection Finset MvPolynomial


variable {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev Point (n : ℕ) := Fin n → ℝ
abbrev Mat (n : ℕ) (ι : Type) := Matrix ι ι (Poly n)

def evalM (x : Point n) : Mat n ι →+* Matrix ι ι ℝ := (eval x).mapMatrix

theorem evalM_apply (x : Point n) (M : Mat n ι) (i j : ι) :
    evalM x M i j = eval x (M i j) := rfl

theorem evalM_scale (x : Point n) (f : Poly n) (M : Mat n ι) :
    evalM x (f • M) = eval x f • evalM x M := by
  ext i j
  exact map_mul (eval x) f (M i j)

def pd (a : Fin n) (M : Mat n ι) := M.map (pderiv a)

theorem pderiv_degree (a : Fin n) (f : Poly n) : (pderiv a f).totalDegree ≤ f.totalDegree := by
  apply Finset.sup_le
  intro b hb
  have h : (pderiv a f).coeff b ≠ 0 := mem_support_iff.mp hb
  rw [coeff_pderiv] at h
  have hu := le_totalDegree (mem_support_iff.mpr (left_ne_zero_of_mul h))
  change (b + Finsupp.single a 1).degree ≤ f.totalDegree at hu
  rw [map_add] at hu
  exact (Nat.le_add_right _ _).trans hu

def Small (M : Mat n ι) (k : ℕ) := ∀ i j, (M i j).totalDegree ≤ k

namespace Small

variable {A B : Mat n ι} {a b : ℕ}

omit [Fintype ι] [DecidableEq ι] in
theorem mono (h : Small A a) (he : a ≤ b) : Small A b :=
  fun i j => (h i j).trans he

omit [Fintype ι] [DecidableEq ι] in
theorem add (h : Small A a) (g : Small B a) : Small (A+B) a :=
  fun i j => (totalDegree_add _ _).trans (max_le (h i j) (g i j))

omit [Fintype ι] [DecidableEq ι] in
theorem sub (h : Small A a) (g : Small B a) : Small (A-B) a := by
  rw [sub_eq_add_neg]
  exact h.add (fun i j => by simpa using g i j)

omit [DecidableEq ι] in
theorem mul (h : Small A a) (g : Small B b) : Small (A*B) (a+b) := by
  intro i j
  rw [Matrix.mul_apply]
  exact totalDegree_finsetSum_le (fun k _ => (totalDegree_mul _ _).trans (Nat.add_le_add (h i k) (g k j)))

omit [Fintype ι] [DecidableEq ι] in
theorem scale (h : Small A a) {f : Poly n} (g : f.totalDegree ≤ b) : Small (f • A) (b+a) :=
  fun i j => (totalDegree_mul _ _).trans (Nat.add_le_add g (h i j))

omit [Fintype ι] [DecidableEq ι] in
theorem deriv (h : Small A a) (j : Fin n) : Small (pd j A) a :=
  fun k l => (pderiv_degree j _).trans (h k l)

end Small

end SharpPeriods.Flat
