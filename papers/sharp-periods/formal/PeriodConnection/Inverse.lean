module

public import PeriodConnection.Pivot

@[expose] public section

/-!
# A common polynomial inverse on one chart

One variable for the reciprocal of the determinant suffices.
Cramer numerators give simultaneous preimages of all the
low-degree monomials, with a uniform parameter degree.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Connection

open scoped BigOperators

open Finset MvPolynomial


abbrev Extended (m d q : ℕ) := Option (Slot m d q)
abbrev Place (m d q : ℕ) := Input (Extended m d q)

namespace Pivot

variable {m d q : ℕ} (T : Pivot m d q)

def lift (s : Coeffs m d q) : Place m d q := fun
  | none => (T.discriminant s)⁻¹
  | some a => flatten s a

theorem read_lift (s : Coeffs m d q) : read some (T.lift s) = s := rfl

def inverse (z : Place m d q) (y : Input (Key m d q)) : Input (Key m d q) :=
  z none • (T.matrix (read some z)).cramer y

theorem inverse_degree (y : Input (Key m d q)) (j : Key m d q) :
    Param (fun z => T.inverse z y j) (1 + Fintype.card (Key m d q)) := by
  have he := Param.cramer (T.matrix_linear some) (fun i => Param.constant (y i)) j
  simpa only [inverse, Pi.smul_apply, smul_eq_mul, mul_one] using
    (Param.coord none).mul he

theorem inverse_apply (s : Coeffs m d q) (hs : s ∈ T.regular) (y : Input (Key m d q)) :
    (T.matrix s).mulVec (T.inverse (T.lift s) y) = y := by
  have hn : (T.matrix s).det ≠ 0 := hs
  rw [inverse, read_lift, Matrix.mulVec_smul, Matrix.mulVec_cramer, smul_smul]
  exact (inv_mul_cancel₀ hn) ▸ one_smul ℝ y

def response (z : Place m d q) (y : Input (Key m d q)) : Factors m q :=
  ∑ j, T.inverse z y j • T.weights j

theorem response_shape (y : Input (Key m d q)) (a : Axis m q) :
    Shape (fun z => T.response z y a) (excess m d q) (1+Fintype.card (Key m d q)) := by
  simp only [response, Finset.sum_apply, Pi.smul_apply]
  exact Shape.sum _ fun j _ =>
    Shape.scale (a := 0) (b := 1+Fintype.card (Key m d q)) (T.inverse_degree y j) (Shape.constant (a := 0) _ (T.degree j a))

theorem response_sum (s : Coeffs m d q) (y : Input (Key m d q)) :
    combine (columns (poly s)) (T.response (T.lift s) y) =
      ∑ j, T.inverse (T.lift s) y j • T.terms s j := by
  simp only [response, terms, combine, Finset.sum_apply, Pi.smul_apply, Finset.sum_smul,
    Finset.smul_sum, smul_assoc]
  rw [Finset.sum_comm]

theorem response_solve (s : Coeffs m d q) (hs : s ∈ T.regular)
    (w : Rows m q) (hw : ∀ i, (w i).totalDegree ≤ cutoff m d q) :
    combine (columns (poly s)) (T.response (T.lift s) (extract (cutoff m d q) w)) = w := by
  rw [response_sum]
  let b := T.inverse (T.lift s) (extract (cutoff m d q) w)
  change ∑ j, b j • T.terms s j = w
  refine extract_ext ?_ hw ?_
  · intro i
    simp only [Finset.sum_apply, Pi.smul_apply]
    exact totalDegree_finsetSum_le fun j _ =>
      (totalDegree_smul_le _ _).trans ((T.terms_shape id j i).degree (flatten s))
  · have he := T.inverse_apply s hs (extract (cutoff m d q) w)
    change (T.matrix s).mulVec b = _ at he
    rw [← he]
    funext a
    simp only [Matrix.mulVec, dotProduct, matrix, Matrix.of_apply, extract, flatten, coefficients,
      Finset.sum_apply, Pi.smul_apply, coeff_sum, smul_eq_C_mul, coeff_C_mul]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem reaches (s : Coeffs m d q) (hs : s ∈ T.regular) :
    Reaches (poly s) (cutoff m d q) (excess m d q) :=
  fun v hv => ⟨_, fun a => (T.response_shape _ a).degree _, T.response_solve s hs v hv⟩

end Pivot

end SharpPeriods.Connection
