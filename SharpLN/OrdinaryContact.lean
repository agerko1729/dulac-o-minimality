module

public import SharpLN.OrdinaryEuclidean
public import SharpLN.OrdinaryBundle
public import SharpLN.OrdinaryTravel
import Mathlib.Algebra.MvPolynomial.CommRing

@[expose] public section

/-!
# Euclidean coefficients of the contact form

The reindexed contact matrix has degree bounded by the
original format, independently of the test system.
-/

namespace SharpLN.Ordinary.LocalGraph

open MvPolynomial FiberDescent

noncomputable section

set_option autoImplicit false

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {a : I → ℝ} {B : ℕ} (H : LocalGraph I J a B)

def column (k : J) : I ⊕ J → Pol I J :=
  Sum.elim (fun i => -H.rule i k) (fun j => C (if k = j then 1 else 0))

theorem column_degree (k : J) (i : I ⊕ J) : (H.column k i).totalDegree ≤ B := by
  cases i with
  | inl i => simpa [column] using H.degree i k
  | inr j => simp only [column, Sum.elim_inr, totalDegree_C, Nat.zero_le]

theorem column_eval (z v : I ⊕ J → ℝ) (k : J) :
    (∑ i, MvPolynomial.eval z (H.column k i) * v i) = H.contact z v k := by
  rw [Fintype.sum_sum_type]
  simp [column, contact, mul_comm, sub_eq_add_neg, add_comm]

def bundle : Bundle (Fintype.card (I ⊕ J)) (Fintype.card J) := fun i j =>
  rename (Fintype.equivFin (I ⊕ J))
    (H.column ((Fintype.equivFin J).symm i) ((Fintype.equivFin (I ⊕ J)).symm j))

theorem bundle_degree (i j) : (H.bundle i j).totalDegree ≤ B :=
  (totalDegree_rename_le _ _).trans (H.column_degree _ _)

theorem bundle_eval (z v : SpaceE (I ⊕ J)) :
    evaluate H.bundle z v = intoE J (H.contact (fromE _ z) (fromE _ v)) := by
  ext i
  rw [evaluate_apply, intoE_apply, ← H.column_eval]
  rw [← Equiv.sum_comp (Fintype.equivFin (I ⊕ J))]
  simp only [bundle, eval_rename, Equiv.symm_apply_apply]
  rfl

end
end SharpLN.Ordinary.LocalGraph
