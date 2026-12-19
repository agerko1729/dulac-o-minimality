module

public import SharpLN.Specialization
public import Mathlib.Algebra.MvPolynomial.Equiv

/-!
# Polynomial degrees in the last coordinate

Separate the last variable and track its degree and the total
degree of the coefficient polynomials independently.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN.Delineation

open MvPolynomial

noncomputable section

variable {σ : Type*} {p q : Family σ} {k d e n : ℕ}

structure Bounded (p : Family σ) (d : ℕ) : Prop where
  vertical : p.natDegree ≤ d
  base : ∀ j, (p.coeff j).totalDegree ≤ d

theorem Bounded.mono (h : Bounded p d) (he : d ≤ e) : Bounded p e :=
  ⟨h.vertical.trans he, fun j => (h.base j).trans he⟩

theorem Bounded.axis : Bounded (Polynomial.X : Family σ) 1 :=
  ⟨by simp, by intro j; rw [Polynomial.coeff_X]; split <;> simp⟩

theorem Bounded.der (h : Bounded p d) : Bounded p.derivative d := by
  refine ⟨(Polynomial.natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans h.vertical), ?_⟩
  intro j
  rw [Polynomial.coeff_derivative]
  apply (totalDegree_mul _ _).trans
  have he : ((j : Base σ) + 1) = C (j+1 : ℝ) := by simp
  simpa only [he, totalDegree_C, add_zero] using h.base (j+1)

theorem Bounded.iterate (h : Bounded p d) (j : ℕ) : Bounded (Polynomial.derivative^[j] p) d := by
  induction j with
  | zero => exact h
  | succ j ih => rw [Function.iterate_succ_apply']; exact ih.der

theorem Bounded.mul (hp : Bounded p d) (hq : Bounded q e) : Bounded (p*q) (d+e) := by
  refine ⟨Polynomial.natDegree_mul_le.trans (Nat.add_le_add hp.vertical hq.vertical), ?_⟩
  intro j
  rw [Polynomial.coeff_mul]
  apply totalDegree_finsetSum_le
  exact fun _ _ => (totalDegree_mul _ _).trans (Nat.add_le_add (hp.base _) (hq.base _))

def separate (p : Base (Fin (n+1))) : Family (Fin n) :=
  optionEquivLeft _ _ (rename finSuccEquivLast p)

theorem separate_bound (p : Base (Fin (n+1))) : Bounded (separate p) p.totalDegree := by
  unfold separate
  have h := totalDegree_rename_le finSuccEquivLast p
  constructor
  · rw [natDegree_optionEquivLeft]
    exact (degreeOf_le_totalDegree _ _).trans h
  · exact fun j => (totalDegree_coeff_optionEquivLeft_le ℝ (Fin n) _ j).trans h

theorem separate_eval (p : Base (Fin (n+1))) (x : Fin n → ℝ) (t : ℝ) :
    (fiber (separate p) x).eval t = eval (Fin.snoc x t) p := by
  rw [fiber, separate, ← optionEquivLeft_elim_eval, eval_rename]
  congr 2
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i <;> simp

/-- Write a family as a polynomial again, inserting one last variable. -/
def flatten (p : Family (Fin n)) : Base (Fin (n+1)) :=
  ∑ j ∈ Finset.range (p.natDegree+1), rename Fin.castSucc (p.coeff j) * X (Fin.last n)^j

theorem flatten_eval (p : Family (Fin n)) (x : Fin n → ℝ) (t : ℝ) :
    eval (Fin.snoc x t) (flatten p) = (fiber p x).eval t := by
  have h : Fin.snoc x t ∘ Fin.castSucc = x := by funext j; simp
  simp only [flatten, eval_sum, eval_mul, eval_pow, eval_rename, h, eval_X, Fin.snoc_last,
    fiber, Polynomial.eval_map, Polynomial.eval₂_eq_sum_range]

theorem Bounded.flatten {p : Family (Fin n)} (h : Bounded p d) :
    (flatten p).totalDegree ≤ 2*d := by
  unfold Delineation.flatten
  apply totalDegree_finsetSum_le
  intro j hj
  have hb := (totalDegree_rename_le Fin.castSucc (p.coeff j)).trans (h.base _)
  have hv := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)).trans h.vertical
  rw [two_mul]
  exact (totalDegree_mul _ _).trans (Nat.add_le_add hb (by simpa using hv))

end
end SharpLN.Delineation
