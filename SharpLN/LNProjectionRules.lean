module

public import SharpLN.AppendLNChains

@[expose] public section

/-!
# Linear polynomials extracting the real and imaginary parts

Apply these to the two blocks formed by a chain and its
conjugate. The coefficient norm is bounded by two.
-/

namespace SharpLN.LN.Chain

open MvPolynomial SharpLN.Polynomial

set_option autoImplicit false

noncomputable section

variable {m : ℕ}

def component (u : Bool) (z : ℂ) : ℝ := if u then z.im else z.re

def factor (u : Bool) : ℂ := if u then -Complex.I/2 else 1/2

private theorem factor_norm (u : Bool) : ‖factor u‖ ≤ 1 := by
  cases u <;> norm_num [factor,norm_div]

def part (u : Bool) (z w : ℂ) := factor u*z + star (factor u)*w

theorem part_bound (u : Bool) (z w : ℂ) : ‖part u z w‖ ≤ ‖z‖+‖w‖ := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,norm_star]
  exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) (factor_norm u))
    (mul_le_of_le_one_left (norm_nonneg _) (factor_norm u))

theorem part_value (u : Bool) (z : ℂ) : part u z (star z) = (component u z : ℂ) := by
  cases u <;> apply Complex.ext <;>
    simp [part,component,factor,Complex.mul_re,Complex.mul_im] <;> ring

def projectionRule (u : Bool) (i : Fin m) : MvPolynomial (Fin (m+m)) ℂ :=
  C (factor u)*X (Fin.castAdd m i) + C (star (factor u))*X (Fin.natAdd m i)

theorem projection_eval (u : Bool) (i : Fin m) (z w : Space m) :
    eval (Fin.append z w) (projectionRule u i) = part u (z i) (w i) := by
  simp only [projectionRule,part,eval_add,eval_mul,eval_C,eval_X,Fin.append_left,Fin.append_right]

theorem projection_degree (u : Bool) (i : Fin m) : (projectionRule u i).totalDegree ≤ 1 := by
  unfold projectionRule
  exact (totalDegree_add _ _).trans (max_le
    ((totalDegree_mul _ _).trans (by simp)) ((totalDegree_mul _ _).trans (by simp)))

theorem projection_norm (u : Bool) (i : Fin m) : norm₁ (projectionRule u i) ≤ 2 := by
  unfold projectionRule
  refine ((norm₁_add_le _ _).trans (add_le_add (norm₁_mul_le _ _) (norm₁_mul_le _ _))).trans ?_
  simp only [norm₁_C,norm₁_X,norm_star,mul_one]
  linarith [factor_norm u]

end

end SharpLN.LN.Chain
