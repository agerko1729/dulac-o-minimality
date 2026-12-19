module

public import PeriodConnection.Slots
public import PeriodConnection.Specialization
public import PeriodConnection.Cramer

@[expose] public section

/-!
# A square matrix for the finite coefficient calculation

Choose polynomial preimages at one diagonal specialization.
At other coefficients take their images as columns. This
square matrix is the identity at the chosen point. Its
determinant is a single simultaneous exceptional polynomial.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Connection

open scoped BigOperators

open Finset MvPolynomial


variable {m d q : ℕ} {σ : Type}

abbrev Key (m d q : ℕ) := Slot m (cutoff m d q) q
abbrev Factors (m q : ℕ) := Axis m q → Poly m

structure Pivot (m d q : ℕ) where
  base : Coeffs m d q
  weights : Key m d q → Factors m q
  degree : ∀ i a, (weights i a).totalDegree ≤ excess m d q
  solves : ∀ i, combine (columns (poly base)) (weights i) = units i

theorem exists_pivot (m d q : ℕ) (hd : 0 < d) : Nonempty (Pivot m d q) := by
  obtain ⟨s, hs⟩ := exists_reaches m d q hd
  have hh (i : Key m d q) : ∃ b, (∀ a, (b a).totalDegree ≤ excess m d q) ∧
      combine (columns (poly s)) b = units i := hs _ (units_degree i)
  choose w hv he using hh
  exact ⟨⟨s, w, hv, he⟩⟩

theorem columns_shape (f : Slot m d q → σ) (a : Axis m q) (i : Fin q) :
    Shape (fun z => columns (poly (read f z)) a i) d 1 := by
  cases a with
  | inl j => exact (input_shape f i).euler j
  | inr j =>
    by_cases h : i = j
    · simpa [columns, h, basis] using input_shape f j
    · simpa [columns, h, basis] using Shape.constant (a := 1) (d := d) (σ := σ) (0 : Poly m) (by simp)

namespace Pivot

variable (T : Pivot m d q)

def terms (s : Coeffs m d q) (j : Key m d q) := combine (columns (poly s)) (T.weights j)

def matrix (s : Coeffs m d q) : Matrix (Key m d q) (Key m d q) ℝ :=
  Matrix.of fun i j => extract (cutoff m d q) (T.terms s j) i

theorem identity : T.matrix T.base = 1 := by
  ext i j
  simp only [matrix, Matrix.of_apply, terms, T.solves, extract_units, Matrix.one_apply]

theorem terms_shape (f : Slot m d q → σ) (j : Key m d q) (i : Fin q) :
    Shape (fun z => T.terms (read f z) j i) (cutoff m d q) 1 := by
  simp only [terms, combine_coord]
  apply Shape.sum
  intro a _
  have hh := (Shape.constant (a := 0) (T.weights j a) (T.degree j a)).mul (columns_shape f a i)
  rw [← cutoff_eq (show 0 < m+q from by have := i.isLt; omega)] at hh
  exact hh

theorem matrix_linear (f : Slot m d q → σ) (i j : Key m d q) :
    Param (fun z => T.matrix (read f z) i j) 1 :=
  (T.terms_shape f j i.1).coeff i.2.val

def discriminant (s : Coeffs m d q) := (T.matrix s).det

theorem discriminant_degree (f : Slot m d q → σ) :
    Param (fun z => T.discriminant (read f z)) (Fintype.card (Key m d q)) := by
  simpa only [discriminant, mul_one] using Param.det (T.matrix_linear f)

def regular : Set (Coeffs m d q) := {s | T.discriminant s ≠ 0}

theorem regular_base : T.base ∈ T.regular := by simp [regular, discriminant, T.identity]

end Pivot

end SharpPeriods.Connection
