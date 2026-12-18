module

public import SharpLN.PathPolynomial
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Polynomial perturbation with separated highest powers

Adding `t * ∑ i, x i ^ (N+1)` makes the gradient system solvable
for each `x i ^ N` as a polynomial of degree less than `N`, as
long as the original polynomial has degree less than `N`.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN.Minima

open MvPolynomial Set

noncomputable section
variable {m : ℕ}

theorem eval_cont (P : MvPolynomial (Fin m) ℝ) :
    Continuous (fun x => eval x P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using (continuous_const : Continuous (fun _ : Fin m → ℝ => a))
  | add p q hp hq => simpa only [eval_add] using hp.fun_add hq
  | mul_X p i hp => simpa only [eval_mul, eval_X] using hp.fun_mul (continuous_apply i)

def perturb (P : MvPolynomial (Fin m) ℝ) (N : ℕ) (t : ℝ) (x : Fin m → ℝ) : ℝ :=
  eval x P + t * ∑ i, x i ^ (N+1)

theorem continuous_perturb (P : MvPolynomial (Fin m) ℝ) (N : ℕ) :
    Continuous (Function.uncurry (perturb P N)) := by
  exact ((eval_cont P).comp continuous_snd).add (continuous_fst.mul
    (continuous_finsetSum _ fun i _ => ((continuous_apply i).comp continuous_snd).pow _))

private theorem eval_line (P : MvPolynomial (Fin m) ℝ) (x : Fin m → ℝ) (i : Fin m) :
    HasDerivAt (fun s => eval (Function.update x i s) P) (eval x (pderiv i P)) (x i) := by
  let V (j : Fin m) : MvPolynomial (Fin m) ℝ := if j = i then 1 else 0
  have hv : ∀ j, HasDerivAt (fun s => Function.update x i s j)
      (eval (Function.update x i (x i)) (V j)) (x i) := by
    intro j
    by_cases hj : j = i
    · subst j
      simpa [V] using hasDerivAt_id' (x i)
    · simpa [V, hj] using hasDerivAt_const (x i) (x j)
  have he : PathPolynomial.diff V P = pderiv i P := by
    simp [PathPolynomial.diff, V, mul_ite]
  simpa only [Function.update_eq_self, he] using
    PathPolynomial.path_derivative V (Function.update x i) (x i) hv P

private theorem powers_line (N : ℕ) (x : Fin m → ℝ) (i : Fin m) :
    HasDerivAt (fun s => ∑ j, Function.update x i s j ^ (N+1))
      ((N+1 : ℕ) * x i ^ N) (x i) := by
  have hj (j : Fin m) : HasDerivAt (fun s => Function.update x i s j ^ (N+1))
      (if j = i then (N+1 : ℕ) * x i ^ N else 0) (x i) := by
    by_cases he : j = i
    · subst j
      simpa using hasDerivAt_pow (N+1) (x i)
    · simpa [he] using hasDerivAt_const (x i) (x j ^ (N+1))
  simpa using HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => hj j)

def residual (P : MvPolynomial (Fin m) ℝ) (N : ℕ) (t : ℝ) (i : Fin m) :
    MvPolynomial (Fin m) ℝ :=
  C (-(t * (N+1 : ℕ))⁻¹) * pderiv i P

theorem residual_degree (P : MvPolynomial (Fin m) ℝ) (N : ℕ) (t : ℝ) (i : Fin m) :
    (residual P N t i).totalDegree ≤ P.totalDegree := by
  unfold residual
  exact (totalDegree_mul _ _).trans (by simpa only [totalDegree_C, zero_add] using PathPolynomial.partial_degree i P)

theorem gradient_system (P : MvPolynomial (Fin m) ℝ) (N : ℕ) {t : ℝ} (ht : 0 < t)
    {x : Fin m → ℝ} (hx : IsLocalMin (perturb P N t) x) (i : Fin m) :
    x i ^ N = eval x (residual P N t i) := by
  have hm : IsLocalMin ((perturb P N t) ∘ Function.update x i) (x i) := by
    apply IsLocalMin.comp_continuous
    · simpa using hx
    · fun_prop
  have hd := (eval_line P x i).fun_add ((powers_line N x i).const_mul t)
  have hz := hm.hasDerivAt_eq_zero hd
  have hne : t * (N+1 : ℕ) ≠ 0 := by positivity
  simp only [residual, eval_mul, eval_C]
  rw [neg_mul, ← mul_neg, eq_inv_mul_iff_mul_eq₀ hne]
  linarith

end
end SharpLN.Minima
