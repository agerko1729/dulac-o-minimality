module

public import PeriodConnection.Shape
public import PeriodConnection.Space

@[expose] public section

/-!
# A finite basis of labeled coefficient slots

Slots are pairs of a label and a bounded monomial. A specialization
can read them among a larger set of input coordinates, which allows
an extra coordinate for a common reciprocal.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Connection

open scoped BigOperators

open Finset MvPolynomial


abbrev Slot (m d q : ℕ) := Fin q × Power m d

variable {m d q : ℕ} {σ : Type}

def read (f : Slot m d q → σ) (z : Input σ) : Coeffs m d q := fun i j => z (f (i,j))

def flatten (s : Coeffs m d q) : Input (Slot m d q) := fun a => s a.1 a.2

theorem input_shape (f : Slot m d q → σ) (i : Fin q) :
    Shape (fun z => poly (read f z) i) d 1 :=
  Shape.of_coefficients (fun z _ j => z (f (i,j))) (fun j => Param.coord (f (i,j)))

def units (a : Slot m d q) : Rows m q :=
  Pi.single a.1 (monomial a.2.val 1)

theorem units_degree (a : Slot m d q) (i : Fin q) : (units a i).totalDegree ≤ d := by
  by_cases h : i = a.1
  · subst i
    simpa [units] using (totalDegree_monomial_le a.2.val (1 : ℝ)).trans a.2.prop
  · simp [units, h]

def extract (k : ℕ) (v : Rows m q) : Input (Slot m k q) := flatten (coefficients k v)

theorem extract_units (a b : Slot m d q) :
    extract d (units a) b = if b = a then 1 else 0 := by
  classical
  obtain ⟨i, e⟩ := a
  obtain ⟨j, w⟩ := b
  by_cases h : j = i
  · subst j
    simp [extract, units, flatten, coefficients, coeff_monomial, Subtype.ext_iff, eq_comm]
  · simp [extract, units, flatten, coefficients, h]

theorem extract_ext {v w : Rows m q} (hv : ∀ i, (v i).totalDegree ≤ d)
    (hw : ∀ i, (w i).totalDegree ≤ d) (h : extract d v = extract d w) : v = w := by
  have he : coefficients d v = coefficients d w := by
    exact funext fun i => funext fun j => congrFun h (i, j)
  funext i
  rw [← poly_rep v hv i, ← poly_rep w hw i, he]

def reconstruct (v : Input (Slot m d q)) : Rows m q := ∑ a, v a • units a

theorem reconstruct_apply (v : Input (Slot m d q)) (i : Fin q) :
    reconstruct v i = poly (read id v) i := by
  classical
  rw [reconstruct, Fintype.sum_prod_type, Finset.sum_comm]
  simp [units, Pi.single_apply, poly, read, smul_ite, smul_monomial]

theorem reconstruct_extract (v : Rows m q) (hv : ∀ i, (v i).totalDegree ≤ d) :
    reconstruct (extract d v) = v := by
  funext i
  rw [reconstruct_apply]
  exact poly_rep v hv i

end SharpPeriods.Connection
