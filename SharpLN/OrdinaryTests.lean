module

public import SharpLN.OrdinaryTangent
public import SharpLN.OrdinarySigns
import SharpLN.RootTest
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

/-!
# A polynomial determinant test for transversality

One determinant of horizontal partial derivatives tests
injectivity. Its degree grows only linearly with the degree
of the given zero system.
-/

namespace SharpLN.Ordinary.LocalGraph

open Set MvPolynomial FiberDescent

noncomputable section

set_option autoImplicit false

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
  {a : I → ℝ} {B : ℕ} (H : LocalGraph I J a B) (Q : I → Pol I J)

def field (i : I) : PolyField (I ⊕ J) :=
  Sum.elim (fun j => C (if j = i then 1 else 0)) (H.rule i)

theorem field_degree (i : I) (j : I ⊕ J) : (H.field i j).totalDegree ≤ B := by
  cases j
  · simp only [field, Sum.elim_inl, totalDegree_C, Nat.zero_le]
  · exact H.degree i _

theorem field_value (z : I ⊕ J → ℝ) (i : I) : value (H.field i) z = H.horizontal z i := by
  funext k
  cases k <;> simp [value, field, horizontal, Pi.single_apply]

def matrix : Matrix I I (Pol I J) := fun i j => PathPolynomial.diff (H.field j) (Q i)

theorem restriction_matrix (z : I ⊕ J → ℝ) :
    H.restriction Q z = ((H.matrix Q).map (MvPolynomial.eval z)).mulVec := by
  funext w i
  unfold restriction frame Matrix.mulVec dotProduct
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, ← H.field_value, smul_eq_mul, mul_comm]
  exact congrArg (fun v => v * w j) (gradient_diff _ _ _)

theorem injective_iff (z : I ⊕ J → ℝ) :
    Function.Injective (H.restriction Q z) ↔ MvPolynomial.eval z (H.matrix Q).det ≠ 0 := by
  rw [restriction_matrix, RingHom.map_det, Matrix.mulVec_injective_iff_isUnit,
    Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  rfl

theorem det_degree {d : ℕ} (hd : ∀ j, (Q j).totalDegree ≤ d) :
    (H.matrix Q).det.totalDegree ≤ 2*B*(d+B) := by
  refine (Delineation.det_degree _ (L := d+B) ?_).trans (Nat.mul_le_mul_right _ H.dim_base)
  exact fun i j => (PathPolynomial.diff_degree _ _ (H.field_degree j) _).trans (Nat.add_le_add_right (hd i) _)

def transverse := {z | (∀ i, MvPolynomial.eval z (Q i) = 0) ∧ Function.Injective (H.restriction Q z)}

theorem transverse_budget {d : ℕ} (hd : ∀ j, (Q j).totalDegree ≤ d) :
    SignBudget id (H.transverse Q) (2*B+1 + (d + 2*B*(d+B))) := by
  let p : Option I → Pol I J := fun i => i.elim (H.matrix Q).det Q
  have hp (i) : (p i).totalDegree ≤ d+2*B*(d+B) := by
    cases i
    · exact (H.det_degree Q hd).trans (Nat.le_add_left _ _)
    · exact (hd _).trans (Nat.le_add_right _ _)
  refine budget_mono (budget_tests p hp ?_) ?_
  · intro x y h
    simp only [transverse, mem_ofPred_eq, injective_iff]
    exact and_congr (forall_congr' fun i => (h (.some i)).2) (not_congr (h .none).2)
  · have := H.dim_base
    rw [Fintype.card_option]
    omega

end
end SharpLN.Ordinary.LocalGraph
