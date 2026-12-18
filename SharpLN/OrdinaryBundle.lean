module

public import SharpLN.OrdinarySigns
import Mathlib.Algebra.MvPolynomial.CommRing
import SharpLN.OrdinaryGradient

@[expose] public section

/-!
# Matrix fields with polynomial entries

The entries in Euclidean coordinates determine the whole
continuous linear map. Their graph adds only one polynomial
test per entry to the cost of the compact support.
-/

namespace SharpLN.Ordinary

open MvPolynomial FiberDescent Set

noncomputable section

set_option autoImplicit false

abbrev Bundle (m q : ℕ) := Fin q → Fin m → MvPolynomial (Fin m) ℝ

variable {m q D : ℕ} (P : Bundle m q)

def unitEntry (i : Fin q) (j : Fin m) : E m →L[ℝ] E q :=
  (EuclideanSpace.proj j).smulRight (EuclideanSpace.single i 1)

def evaluate (x : E m) : E m →L[ℝ] E q :=
  ∑ i, ∑ j, MvPolynomial.eval (coords x) (P i j) • unitEntry i j

theorem evaluate_apply (x v : E m) (i : Fin q) :
    evaluate P x v i = ∑ j, MvPolynomial.eval (coords x) (P i j) * v j := by
  simp [evaluate, unitEntry, Pi.single_apply, mul_ite, Finset.sum_ite_irrel]

theorem evaluate_entry (x : E m) (i : Fin q) (j : Fin m) :
    evaluate P x (EuclideanSpace.single j 1) i = MvPolynomial.eval (coords x) (P i j) := by
  simp [evaluate_apply, PiLp.single_apply, mul_ite]

theorem continuous_evaluate : Continuous (evaluate P) := by
  refine continuous_finsetSum _ (fun i _ => continuous_finsetSum _ (fun j _ => ?_))
  have h : Continuous (fun x => MvPolynomial.eval x (P i j)) :=
    continuous_iff_continuousAt.mpr fun x => (polynomial_deriv (P i j) x).continuousAt
  exact (h.comp (EuclideanSpace.equiv (Fin m) ℝ).continuous).smul continuous_const

theorem equal_entries (A B : E m →L[ℝ] E q) :
    A = B ↔ ∀ i j, A (EuclideanSpace.single j 1) i = B (EuclideanSpace.single j 1) i := by
  refine ⟨fun h => h ▸ fun _ _ => rfl, fun h => ?_⟩
  apply ContinuousLinearMap.ext
  intro v
  have he : v = ∑ j, v j • EuclideanSpace.single j 1 := by
    ext k
    simp [Pi.single_apply, mul_ite]
  rw [he, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, map_smul]
  congr 1
  ext i
  exact h i j

theorem bundle_budget {K : Set (E m)} {d : ℕ} (hK : SignBudget coords K d)
    (hd : ∀ i j, (P i j).totalDegree ≤ D) :
    SignBudget matrixCoords {w | w.1 ∈ K ∧ w.2 = evaluate P w.1} (d + (q*m + D+1)) := by
  let H : E m × (E m →L[ℝ] E q) → E m := Prod.fst
  have hs : SignBudget matrixCoords (H ⁻¹' K) d :=
    budget_affine hK (fun j => X (.inl j)) (by simp) (fun _ _ => eval_X _)
  let T (ij : Fin q × Fin m) : MvPolynomial (Fin m ⊕ (Fin q × Fin m)) ℝ :=
    X (.inr ij) - rename Sum.inl (P ij.1 ij.2)
  have ht (ij) : (T ij).totalDegree ≤ D+1 := by
    refine (totalDegree_sub _ _).trans (max_le (by simp) ?_)
    exact (totalDegree_rename_le _ _).trans ((hd _ _).trans (Nat.le_succ _))
  have he : {w | w.1 ∈ K ∧ w.2 = evaluate P w.1} = (H ⁻¹' K) ∩
      {w | ∀ ij, MvPolynomial.eval (matrixCoords w) (T ij) = 0} := by
    ext w
    have he' : matrixCoords w ∘ Sum.inl = coords w.1 := rfl
    simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, T, eval_sub, eval_X, eval_rename,
      he', sub_eq_zero, Prod.forall, equal_entries, evaluate_entry, H]
    rfl
  rw [he]
  simpa only [Fintype.card_prod, Fintype.card_fin, Nat.add_assoc] using
    budget_inter hs (budget_zero (c := matrixCoords) T ht)

end
end SharpLN.Ordinary
