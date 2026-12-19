module

public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Holomorphic charts from integral affine maps

An integral affine map on log moduli lifts to Laurent monomials
with positive constants. Full rank on real log moduli implies
surjectivity on phases and an invertible complex differential.
The Euler multipliers are exactly the exponents.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN

noncomputable section

variable {ι : Type*}

structure MonomialChart (ι : Type*) where
  offset : ι → ℝ
  exponent : ι → ι → ℤ

namespace MonomialChart

variable [Fintype ι] (T : MonomialChart ι)

def linear (K : Type*) [Field K] : (ι → K) →ₗ[K] (ι → K) where
  toFun x i := ∑ j, (T.exponent i j : K) * x j
  map_add' x y := by ext; simp [mul_add, Finset.sum_add_distrib]
  map_smul' a x := by ext; simp [mul_left_comm, Finset.mul_sum]

def affine (x : ι → ℝ) := T.offset + T.linear ℝ x

def complexAffine (x : ι → ℂ) := (fun i => (T.offset i : ℂ)) + T.linear ℂ x

def map (z : ι → ℂ) (i : ι) : ℂ :=
  Complex.exp (T.offset i) * ∏ j, (z j) ^ T.exponent i j

def expVec (x : ι → ℂ) (i : ι) := Complex.exp (x i)

def logs (z : ι → ℂ) (i : ι) := Real.log ‖z i‖

def positive (x : ι → ℝ) (i : ι) := (Real.exp (x i) : ℂ)

omit [Fintype ι] in
@[simp] theorem logs_positive (x : ι → ℝ) : logs (positive x) = x := by
  funext i
  simp [logs, positive]

omit [Fintype ι] in
@[simp] theorem logs_expVec (x : ι → ℂ) : logs (expVec x) = fun i => (x i).re := by
  funext i
  simp [logs, expVec, Complex.norm_exp]

theorem linear_re (x : ι → ℂ) (i : ι) :
    (T.linear ℂ x i).re = T.linear ℝ (fun j => (x j).re) i := by
  change Complex.reCLM (∑ j, (T.exponent i j : ℂ) * x j) = _
  rw [map_sum]
  simp [linear]

theorem linear_im (x : ι → ℂ) (i : ι) :
    (T.linear ℂ x i).im = T.linear ℝ (fun j => (x j).im) i := by
  change Complex.imCLM (∑ j, (T.exponent i j : ℂ) * x j) = _
  rw [map_sum]
  simp [linear]

theorem real_injective (h : Function.Injective T.affine) : Function.Injective (T.linear ℝ) :=
  fun _ _ he => h (congrArg (T.offset + ·) he)

theorem complex_injective (h : Function.Injective T.affine) : Function.Injective (T.linear ℂ) := by
  intro x y he
  have hr : (fun j => (x j).re) = (fun j => (y j).re) := by
    apply T.real_injective h
    funext i
    simp only [← linear_re, he]
  have hi : (fun j => (x j).im) = (fun j => (y j).im) := by
    apply T.real_injective h
    funext i
    simp only [← linear_im, he]
  exact funext fun i => Complex.ext (congrFun hr i) (congrFun hi i)

theorem map_exp (x : ι → ℂ) : T.map (expVec x) = expVec (T.complexAffine x) := by
  funext i
  change _ = Complex.exp ((T.offset i : ℂ) + ∑ j, (T.exponent i j : ℂ) * x j)
  simp only [Complex.exp_add, Complex.exp_sum, Complex.exp_int_mul, map, expVec]

theorem map_positive (x : ι → ℝ) : T.map (positive x) = positive (T.affine x) := by
  have he (v : ι → ℝ) : positive v = expVec (fun j => (v j : ℂ)) :=
    funext fun j => Complex.ofReal_exp (v j)
  rw [he, map_exp, he]
  congr 1
  funext i
  simp [complexAffine, affine, linear]

theorem map_ne {z : ι → ℂ} (hz : ∀ j, z j ≠ 0) (i : ι) : T.map z i ≠ 0 :=
  mul_ne_zero (Complex.exp_ne_zero _) (Finset.prod_ne_zero_iff.mpr fun j _ => zpow_ne_zero _ (hz j))

theorem map_logs {z : ι → ℂ} (hz : ∀ j, z j ≠ 0) : logs (T.map z) = T.affine (logs z) := by
  have he : z = expVec (fun j => Complex.log (z j)) := funext fun j => (Complex.exp_log (hz j)).symm
  rw [he, map_exp, logs_expVec, logs_expVec]
  funext i
  simp [complexAffine, affine, linear_re]

/-- Prescribe the input log moduli and lift all phases simultaneously. -/
theorem lift (h : Function.Injective T.affine) {z : ι → ℂ} (hz : ∀ i, z i ≠ 0)
    {x : ι → ℝ} (hx : T.affine x = logs z) :
    ∃ v, (∀ j, v j ≠ 0) ∧ logs v = x ∧ T.map v = z := by
  obtain ⟨y, hy⟩ := LinearMap.surjective_of_injective (T.real_injective h)
    (fun i => (Complex.log (z i)).im)
  let t := fun i => Complex.mk (x i) (y i)
  refine ⟨expVec t, fun j => Complex.exp_ne_zero _, logs_expVec _, ?_⟩
  have he : T.complexAffine t = fun i => Complex.log (z i) := by
    funext i
    apply Complex.ext
    · simpa [complexAffine, affine, linear_re, t, logs, Complex.log_re] using congrFun hx i
    · simpa [complexAffine, linear_im, t] using congrFun hy i
  rw [map_exp, he]
  exact funext fun i => Complex.exp_log (hz i)

theorem analytic {z : ι → ℂ} (hz : ∀ j, z j ≠ 0) : AnalyticAt ℂ T.map z := by
  apply analyticAt_pi_iff.mpr
  intro i
  exact analyticAt_const.mul (Finset.analyticAt_fun_prod Finset.univ fun j _ =>
    ((ContinuousLinearMap.proj j : (ι → ℂ) →L[ℂ] ℂ).analyticAt z).zpow (hz j))

omit [Fintype ι] in
private theorem line_deriv (x v : ι → ℂ) :
    HasDerivAt (fun t : ℂ => expVec (x + t • v)) (expVec x * v) 0 := by
  apply hasDerivAt_pi.mpr
  intro i
  have hd := (((hasDerivAt_id' (0 : ℂ)).mul_const (v i)).const_add (x i)).cexp
  simpa [expVec] using hd

/-- In logarithmic tangent coordinates the derivative is a constant matrix. -/
theorem differential {z : ι → ℂ} (hz : ∀ j, z j ≠ 0) (v : ι → ℂ) :
    fderiv ℂ T.map z (z * v) = T.map z * T.linear ℂ v := by
  let x := fun j => Complex.log (z j)
  have he : expVec x = z := funext fun j => Complex.exp_log (hz j)
  have hd : HasFDerivAt T.map (fderiv ℂ T.map z) (expVec (x + (0 : ℂ) • v)) := by
    rw [zero_smul, add_zero, he]
    exact (T.analytic hz).differentiableAt.hasFDerivAt
  have hc := hd.comp_hasDerivAt 0 (line_deriv x v)
  have hmap : T.map ∘ (fun t : ℂ => expVec (x + t • v)) =
      fun t => expVec (T.complexAffine x + t • T.linear ℂ v) := by
    funext t
    simp only [Function.comp_apply, map_exp, complexAffine, map_add, map_smul, add_assoc]
  rw [hmap, he] at hc
  rw [← he, T.map_exp, he]
  exact hc.unique (line_deriv _ _)

theorem bijective (h : Function.Injective T.affine) {z : ι → ℂ} (hz : ∀ j, z j ≠ 0) :
    Function.Bijective (fderiv ℂ T.map z) := by
  have hm (x : ι → ℂ) : z * (x / z) = x := funext fun i => mul_div_cancel₀ _ (hz i)
  have hi : Function.Injective (fderiv ℂ T.map z).toLinearMap := by
    intro x y he
    change fderiv ℂ T.map z x = fderiv ℂ T.map z y at he
    rw [← hm x, ← hm y, differential _ hz, differential _ hz] at he
    have hxy : x / z = y / z := T.complex_injective h
      (funext fun i => mul_left_cancel₀ (T.map_ne hz i) (congrFun he i))
    rw [← hm x, hxy, hm]
  exact ⟨hi, LinearMap.surjective_of_injective hi⟩

end MonomialChart

end

end SharpLN
