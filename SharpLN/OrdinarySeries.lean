module

public import SharpLN.OrdinaryGradient
public import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.ContDiff.Operations

@[expose] public section

/-!
# Smooth polynomial series on an open polydisc

A summable bound on the coefficients with each power of the
degree as weight is stable under partial differentiation.
Consequently one can differentiate the sum in all variables.
-/

namespace SharpLN.Ordinary

open MvPolynomial Set Filter
open scoped Topology ContDiff

noncomputable section

set_option autoImplicit false

variable {σ : Type*} {R : ℝ}

def moment (R : ℝ) (k : ℕ) (p : MvPolynomial σ ℝ) :=
  (p.totalDegree : ℝ)^k * realNorm p * R ^ p.totalDegree

theorem moment_nonneg (hR : 0 ≤ R) (k : ℕ) (p : MvPolynomial σ ℝ) : 0 ≤ moment R k p := by
  have := realNorm_nonneg p
  unfold moment
  positivity

def Converges (P : ℕ → MvPolynomial σ ℝ) (R : ℝ) :=
  ∀ k, Summable (fun n => moment R k (P n))

def series (P : ℕ → MvPolynomial σ ℝ) (x : σ → ℝ) := ∑' n, eval x (P n)

variable {P : ℕ → MvPolynomial σ ℝ}

theorem moment_deriv_le (hR : 1 ≤ R) (k : ℕ) (p : MvPolynomial σ ℝ) (i : σ) :
    moment R k (pderiv i p) ≤ moment R (k+1) p := by
  have hd := PathPolynomial.partial_degree i p
  have h := realNorm_nonneg p
  unfold moment
  rw [pow_succ, mul_assoc ((p.totalDegree : ℝ)^k)]
  exact mul_le_mul (mul_le_mul (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr hd) _)
    (realNorm_partial p i) (realNorm_nonneg _) (by positivity))
    (pow_le_pow_right₀ hR hd) (by positivity) (by positivity)

theorem Converges.deriv (h : Converges P R) (hR : 1 ≤ R) (i : σ) :
    Converges (fun n => pderiv i (P n)) R :=
  fun k => Summable.of_nonneg_of_le (fun _ => moment_nonneg (by positivity) _ _)
    (fun n => moment_deriv_le hR k (P n) i) (h (k+1))

variable [Fintype σ] {x : σ → ℝ}

theorem Converges.summable_eval (h : Converges P R) (hR : 1 ≤ R) (hx : ‖x‖ < R) :
    Summable (fun n => eval x (P n)) := by
  apply Summable.of_norm_bounded (h 0)
  intro n
  simp only [moment, pow_zero, one_mul, Real.norm_eq_abs]
  exact realNorm_eval _ hR (fun i => (norm_le_pi_norm x i).trans hx.le)

def gradSeries (P : ℕ → MvPolynomial σ ℝ) (x : σ → ℝ) : (σ → ℝ) →L[ℝ] ℝ :=
  ∑ i, series (fun n => pderiv i (P n)) x • ContinuousLinearMap.proj i

theorem Converges.gradSum (h : Converges P R) (hR : 1 ≤ R) (hx : ‖x‖ < R) :
    HasSum (fun n => gradient (P n) x) (gradSeries P x) := by
  unfold gradient gradSeries series
  apply hasSum_sum
  intro i _
  exact ((h.deriv hR i).summable_eval hR hx).hasSum.smul_const _

theorem Converges.hasFDerivAt (h : Converges P R) (hR : 1 ≤ R) (hx : ‖x‖ < R) :
    HasFDerivAt (series P) (gradSeries P x) x := by
  let U := Metric.ball (0 : σ → ℝ) R
  have hh : x ∈ U := mem_ball_zero_iff.mpr hx
  have hu := (h 1).mul_left (Fintype.card σ : ℝ)
  have hb (n : ℕ) (y : σ → ℝ) (hy : y ∈ U) :
      ‖gradient (P n) y‖ ≤ (Fintype.card σ : ℝ) * moment R 1 (P n) := by
    have hy' := mem_ball_zero_iff.mp hy
    simpa only [moment, pow_one, mul_assoc] using
      gradient_bound (P n) hR (fun i => (norm_le_pi_norm y i).trans hy'.le)
  have he := hasFDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball (convex_ball _ _).isPreconnected
    (fun n y _ => polynomial_deriv (P n) y) hb hh (h.summable_eval hR hx) hh
  rw [(h.gradSum hR hx).tsum_eq] at he
  exact he

theorem Converges.contDiffAt (h : Converges P R) (hR : 1 ≤ R) (hx : ‖x‖ < R) :
    ContDiffAt ℝ ∞ (series P) x := by
  let U := Metric.ball (0 : σ → ℝ) R
  have hU : U ∈ 𝓝 x := Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hx)
  apply contDiffAt_infty.mpr
  intro n
  induction n generalizing P with
  | zero =>
    exact contDiffAt_zero.mpr ⟨U, hU, fun _ hy =>
      (h.hasFDerivAt hR (mem_ball_zero_iff.mp hy)).continuousAt.continuousWithinAt⟩
  | succ n ih =>
    rw [Nat.cast_succ, contDiffAt_succ_iff_hasFDerivAt]
    refine ⟨gradSeries P, ⟨U, hU, fun _ hy => h.hasFDerivAt hR (mem_ball_zero_iff.mp hy)⟩, ?_⟩
    unfold gradSeries
    apply ContDiffAt.sum
    intro j _
    exact (ih (h.deriv hR j)).fun_smul contDiffAt_const

end
end SharpLN.Ordinary
