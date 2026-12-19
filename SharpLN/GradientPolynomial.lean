module

public import SharpLN.FramePullbacks
public import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Differentiating a polynomial test on a product chain

Include the independent coordinates as well as the chain in
the polynomial vector fields. A derivative in the product
frame costs at most one chain format in test degree.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN.Annular

noncomputable section

open MvPolynomial

namespace ComplexField

variable {ι : Type*}

/-- Differentiation can only lower the degree of each monomial. -/
private theorem partial_degree (i : ι) (p : MvPolynomial ι ℂ) :
    (pderiv i p).totalDegree ≤ p.totalDegree := by
  classical
  apply Finset.sup_le
  intro s hs
  have hc := mem_support_iff.mp hs
  rw [coeff_pderiv] at hc
  have ht := le_totalDegree (mem_support_iff.mpr (left_ne_zero_of_mul hc))
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)] at ht
  exact (Nat.le_add_right _ _).trans ht

variable [Fintype ι]

/-- Differentiate the polynomial along a fixed polynomial vector field. -/
def diff (V : ι → MvPolynomial ι ℂ) (p : MvPolynomial ι ℂ) : MvPolynomial ι ℂ :=
  ∑ i, pderiv i p * V i

private theorem diff_add (V : ι → MvPolynomial ι ℂ) (p q : MvPolynomial ι ℂ) :
    diff V (p + q) = diff V p + diff V q := by
  simp only [diff, map_add, add_mul, Finset.sum_add_distrib]

private theorem diff_mul (V : ι → MvPolynomial ι ℂ) (p q : MvPolynomial ι ℂ) :
    diff V (p*q) = diff V p * q + p * diff V q := by
  simp only [diff, pderiv_mul, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem diff_X (V : ι → MvPolynomial ι ℂ) (i : ι) : diff V (X i) = V i := by
  classical
  unfold diff
  rw [Finset.sum_eq_single i]
  · rw [pderiv_X_self, one_mul]
  · intro j _ hj
    rw [pderiv_X_of_ne hj.symm, zero_mul]
  · simp

private theorem diff_degree (V : ι → MvPolynomial ι ℂ) (d : ℕ)
    (hV : ∀ i, (V i).totalDegree ≤ d) (p : MvPolynomial ι ℂ) :
    (diff V p).totalDegree ≤ p.totalDegree + d := by
  apply totalDegree_finsetSum_le
  intro i _
  exact (totalDegree_mul _ _).trans (Nat.add_le_add (partial_degree _ _) (hV i))

end ComplexField

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Product ι} {l : ℝ} {m B d : ℕ}
  (G : Chain A l m B)

def Product.framePoly (A : Product ι) (i : ι) : Poly ι m :=
  if i ∈ A.euler then X (.inl i) else 1

omit [Fintype ι] in
theorem Product.framePoly_degree (A : Product ι) (i : ι) : (A.framePoly (m := m) i).totalDegree ≤ 1 := by
  unfold framePoly
  split <;> simp

def Chain.field (i : ι) : ι ⊕ Fin m → Poly ι m
  | .inl j => if i = j then A.framePoly i else 0
  | .inr j => G.rule i j

theorem Chain.field_degree (i : ι) (j : ι ⊕ Fin m) : (G.field i j).totalDegree ≤ B := by
  cases j with
  | inl j =>
    simp only [field]
    split
    · exact (A.framePoly_degree i).trans (by have := G.format_ge; omega)
    · simp
  | inr j => exact G.degree_le i j

def Chain.derive (i : ι) (H : Poly ι m) := ComplexField.diff (G.field i) H

theorem Chain.derive_degree (i : ι) (H : Poly ι m) :
    (G.derive i H).totalDegree ≤ H.totalDegree + B :=
  ComplexField.diff_degree _ _ (G.field_degree i) H

theorem Chain.field_eq (i : ι) (j : ι ⊕ Fin m) {z : ι → ℂ} (hz : z ∈ A.P l) :
    A.D i (onGraph (X j) G.val) z = onGraph (G.field i j) G.val z := by
  cases j with
  | inl j =>
    by_cases he : i = j
    · subst j
      simp only [field, ↓reduceIte, onGraph, Product.D, eval_X, Sum.elim_inl, Function.update_self]
      by_cases hi : i ∈ A.euler <;> simp [Product.framePoly, hi]
    · simp only [field, ite_eq_right he, onGraph, Product.D, eval_X, Sum.elim_inl,
        Function.update_of_ne (Ne.symm he), deriv_const, mul_zero, map_zero]
  | inr j => simpa only [field, Product.D, onGraph, eval_X, Sum.elim_inr] using G.ode z hz i j

theorem Chain.derive_eq (i : ι) (H : Poly ι m) {z : ι → ℂ} (hz : z ∈ A.P l) :
    A.D i (onGraph H G.val) z = onGraph (G.derive i H) G.val z := by
  let y := fun t => Sum.elim (Function.update z i t) (G.val (Function.update z i t))
  have hd (P : Poly ι m) : DifferentiableAt ℂ (fun t => eval (y t) P) (z i) :=
    coordinate_diff (G.onGraph_diff P hz) i
  have he : y (z i) = Sum.elim z (G.val z) := by simp only [y, Function.update_eq_self]
  have hr (P : Poly ι m) : A.D i (onGraph P G.val) z =
      A.frame z i * deriv (fun t => eval (y t) P) (z i) := rfl
  unfold derive
  induction H using MvPolynomial.induction_on with
  | C a =>
    have h : ComplexField.diff (G.field i) (C a) = 0 := by simp [ComplexField.diff]
    simp only [h, onGraph, Product.D, eval_C, deriv_const, mul_zero, map_zero]
  | add P Q hp hq =>
    rw [hr] at hp hq
    rw [ComplexField.diff_add, hr]
    simp only [onGraph, eval_add]
    rw [deriv_fun_add (hd P) (hd Q), mul_add, hp, hq]
    rfl
  | mul_X P j hp =>
    have hq := G.field_eq i j hz
    rw [hr] at hp hq
    rw [ComplexField.diff_mul, ComplexField.diff_X, hr]
    simp only [onGraph, eval_add, eval_mul]
    rw [deriv_fun_mul (hd P) (hd (X j)), he, mul_add, ← mul_assoc, hp,
      mul_left_comm (A.frame z i), hq]
    rfl

/-- Polynomial system for an ordinary gradient value. -/
def Chain.gradientTests (H : Poly ι m) (hd : H.totalDegree ≤ d) (a : ι → ℝ) :
    Tests ι m (d + B) where
  test i := G.derive i H + A.framePoly i * C (-(a i : ℂ))
  degree_le i := by
    refine (totalDegree_add _ _).trans (max_le ((G.derive_degree _ _).trans (by omega)) ?_)
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, add_zero]
    exact (A.framePoly_degree i).trans (by have := G.format_ge; omega)

theorem Chain.gradientTests_eq (H : Poly ι m) (hd : H.totalDegree ≤ d) (a : ι → ℝ)
    {z : ι → ℂ} (hz : z ∈ A.P l) (i : ι) :
    G.system (G.gradientTests H hd a) z i =
      A.frame z i * (partialD (onGraph H G.val) z i - a i) := by
  have he : onGraph (A.framePoly i) G.val z = A.frame z i := by
    by_cases h : i ∈ A.euler <;> simp [Product.framePoly, onGraph, Product.frame, h]
  simp only [system, gradientTests, onGraph, map_add, map_mul, eval_C, sub_eq_add_neg, mul_add]
  exact congrArg₂ (· + ·) (G.derive_eq i H hz).symm (congrArg (· * -(a i : ℂ)) he)

end

end SharpLN.Annular
