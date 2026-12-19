module

public import PeriodDlog.Connection

@[expose] public section

/-!
# Closedness of affine logarithmic differentials

Flatness reduces to pointwise commutation of the coefficient
matrices. The constant residues need not commute pairwise.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Dlog

open scoped BigOperators

open SharpLN.LN SharpPeriods.Boxes Finset Matrix Set MvPolynomial SharpPeriods.Horizontal SharpPeriods.Exponential

namespace Forms

variable {n p r : ℕ} (A : Forms n p) (R : Fin p → Mat r)

theorem vector_rule (x : Space n) (j : Fin n) (i : Fin p) :
    HasDerivAt (fun y : ℂ => A.vector (Function.update x j y) i) (A.linear i j.castSucc) (x j) := by
  let f := fun y : ℂ => A.linear i j.castSucc * y +
    (∑ t ∈ univ.erase j, A.linear i t.castSucc * x t) + A.linear i (Fin.last n)
  have he : (fun y : ℂ => A.vector (Function.update x j y) i) = f := by
    funext y
    rw [vector_eq,speed,← Finset.add_sum_erase _ _ (mem_univ j),Function.update_self]
    unfold f
    congr 2
    exact Finset.sum_congr rfl fun t ht => by rw [Function.update_of_ne (mem_erase.mp ht).1]
  rw [he]
  unfold f
  apply HasDerivAt.add_const
  apply HasDerivAt.add_const
  simpa only [mul_one] using (hasDerivAt_id' (x j)).const_mul (A.linear i j.castSucc)

theorem deriv (x : Space n) (hx : x ∈ A.base) (j k : Fin n) (a b : Fin r) :
    dm j (A.left R k) x a b =
      ∑ i, -(A.linear i k.castSucc * A.linear i j.castSucc) / (A.vector x i)^2 * R i a b := by
  let g := fun i (y : ℂ) => (A.linear i k.castSucc / A.vector (Function.update x j y) i) * R i a b
  have hg (i : Fin p) : HasDerivAt (g i)
      (-(A.linear i k.castSucc*A.linear i j.castSucc)/(A.vector x i)^2*R i a b) (x j) := by
    have hn : A.vector (Function.update x j (x j)) i ≠ 0 := by rw [Function.update_eq_self]; exact hx i
    have h := ((hasDerivAt_const (x j) (A.linear i k.castSucc)).div (A.vector_rule x j i) hn).mul_const (R i a b)
    simpa only [g,Pi.div_apply,Function.update_eq_self,zero_mul,zero_sub] using h
  apply direction_eq_of_slice ((A.left_hol R k a b x hx).differentiableAt)
  simp only [left,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  exact HasDerivAt.fun_sum (fun i _ => hg i)

theorem flat_of_commute (h : ∀ x ∈ A.base, ∀ i j, Commute (A.left R i x) (A.left R j x)) :
    Horizontal.Flat (A.left R) A.base := by
  intro x hx i j
  rw [(h x hx i j).eq]
  congr 1
  ext a b
  rw [A.deriv R _ hx, A.deriv R _ hx]
  simp only [mul_comm (A.linear _ j.castSucc)]

end Forms

end SharpPeriods.Dlog
