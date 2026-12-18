module

public import SharpLN.OrdinaryNorm
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.Operations

@[expose] public section

/-!
# Polynomial gradients in the sup norm

The norm bounds for the first derivative can be iterated
on the list of ordinary polynomial partial derivatives.
-/

namespace SharpLN.Ordinary

open MvPolynomial

noncomputable section

set_option autoImplicit false

variable {σ : Type*} [Fintype σ]

def gradient (p : MvPolynomial σ ℝ) (x : σ → ℝ) : (σ → ℝ) →L[ℝ] ℝ :=
  ∑ i, eval x (pderiv i p) • ContinuousLinearMap.proj i

theorem gradient_apply (p : MvPolynomial σ ℝ) (x v : σ → ℝ) :
    gradient p x v = ∑ i, eval x (pderiv i p) * v i := by simp [gradient]

theorem gradient_diff (V : σ → MvPolynomial σ ℝ) (p : MvPolynomial σ ℝ) (x : σ → ℝ) :
    gradient p x (fun i => eval x (V i)) = eval x (PathPolynomial.diff V p) := by
  simp [gradient_apply, PathPolynomial.diff]

theorem gradient_add (p q : MvPolynomial σ ℝ) (x : σ → ℝ) :
    gradient (p+q) x = gradient p x + gradient q x := by
  simp [gradient, add_smul, Finset.sum_add_distrib]

theorem gradient_mul (p q : MvPolynomial σ ℝ) (x : σ → ℝ) :
    gradient (p*q) x = eval x p • gradient q x + eval x q • gradient p x := by
  ext v
  simp only [gradient_apply, add_apply, smul_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib, pderiv_mul, map_add, map_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem gradient_X (j : σ) (x : σ → ℝ) : gradient (X j) x = ContinuousLinearMap.proj j := by
  classical
  unfold gradient
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hi
    simp [pderiv_X_of_ne hi.symm]
  · simp

theorem polynomial_deriv (p : MvPolynomial σ ℝ) (x : σ → ℝ) :
    HasFDerivAt (fun y => eval y p) (gradient p x) x := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa [gradient] using hasFDerivAt_const (𝕜 := ℝ) a x
  | add p q hp hq => simpa only [eval_add, gradient_add] using hp.fun_add hq
  | mul_X p i hp =>
    simpa only [eval_mul, eval_X, gradient_mul, gradient_X] using hp.fun_mul (hasFDerivAt_apply i x)

theorem gradient_bound (p : MvPolynomial σ ℝ) {R : ℝ} (hr : 1 ≤ R)
    {x : σ → ℝ} (hx : ∀ j, |x j| ≤ R) :
    ‖gradient p x‖ ≤ Fintype.card σ * p.totalDegree * realNorm p * R ^ p.totalDegree := by
  have h := realNorm_nonneg p
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  rw [gradient_apply, Real.norm_eq_abs]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hb (i : σ) : |eval x (pderiv i p)| ≤ p.totalDegree * realNorm p * R ^ p.totalDegree :=
    (realNorm_eval _ hr hx).trans (mul_le_mul (realNorm_partial p i)
      (pow_le_pow_right₀ hr (PathPolynomial.partial_degree _ _)) (by positivity) (by positivity))
  calc
    _ ≤ ∑ _j : σ, (p.totalDegree : ℝ) * realNorm p * R ^ p.totalDegree * ‖v‖ := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul]
      exact mul_le_mul (hb i) (norm_le_pi_norm v i) (abs_nonneg _) (by positivity)
    _ = _ := by simp [mul_assoc]

end
end SharpLN.Ordinary
