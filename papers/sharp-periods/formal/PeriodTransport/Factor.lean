module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Smooth approximation of the positive inverse square root

The function t√t is continuously differentiable across zero.
Dividing it by t²+ε yields a regularized factor with bounded
logarithmic slope and the required support.
-/

namespace SharpPeriods.Transport

open Filter Set
open scoped Topology

set_option autoImplicit false

noncomputable section

def numerator (t : ℝ) := t * Real.sqrt t

theorem numerator_deriv (t : ℝ) : HasDerivAt numerator (3/2 * Real.sqrt t) t := by
  by_cases ht : t = 0
  · subst t
    rw [Real.sqrt_zero,mul_zero,hasDerivAt_iff_tendsto_slope_zero]
    have he : (fun a : ℝ => a⁻¹ • (numerator (0+a)-numerator 0)) = Real.sqrt := by
      funext a
      by_cases ha : a = 0
      · simp [ha,numerator]
      · simp [numerator,smul_eq_mul,ha]
    rw [he]
    simpa using (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds
  have h := (hasDerivAt_id' t).mul (Real.hasDerivAt_sqrt ht)
  have he : 1 * Real.sqrt t + t * (1/(2*Real.sqrt t)) = 3/2 * Real.sqrt t := by
    rcases le_or_gt t 0 with hn | hp
    · simp [Real.sqrt_eq_zero_of_nonpos hn]
    · have hs := Real.sq_sqrt hp.le
      have hne : Real.sqrt t ≠ 0 := by positivity
      field_simp
      nlinarith
  rw [he] at h
  exact h

theorem numerator_smooth : ContDiff ℝ 1 numerator := by
  apply contDiff_one_iff_deriv.mpr
  refine ⟨fun t => (numerator_deriv t).differentiableAt,?_⟩
  have he : deriv numerator = fun t => 3/2 * Real.sqrt t := funext fun t => (numerator_deriv t).deriv
  rw [he]; exact continuous_const.mul Real.continuous_sqrt

def factor (ε t : ℝ) := numerator t / (t^2+ε)

def error (ε t : ℝ) := ε / (t^2+ε)

def elasticity (ε t : ℝ) := -(1/2) + 2*error ε t

def weight (t : ℝ) := (Real.sqrt t)⁻¹

variable {ε : ℝ}

theorem factor_smooth (he : 0 < ε) : ContDiff ℝ 1 (factor ε) :=
  numerator_smooth.div ((contDiff_id.pow 2).add contDiff_const) (fun _ => by positivity)

theorem error_range (he : 0 < ε) (t : ℝ) : error ε t ∈ Icc 0 1 := by
  refine ⟨by unfold error; positivity, (div_le_one (by positivity)).mpr ?_⟩
  linarith [sq_nonneg t]

theorem elasticity_range (he : 0 < ε) (t : ℝ) : -(1/2) ≤ elasticity ε t ∧ elasticity ε t ≤ 2 := by
  obtain ⟨h₁,h₂⟩ := error_range he t
  unfold elasticity; constructor <;> linarith

theorem factor_deriv (he : 0 < ε) (t : ℝ) :
    t * deriv (factor ε) t = elasticity ε t * factor ε t := by
  have h := (numerator_deriv t).div (((hasDerivAt_id' t).fun_pow 2).add_const ε) (show t^2+ε ≠ 0 by positivity)
  change HasDerivAt (factor ε) _ t at h
  rw [h.deriv]
  have ht : t^2+ε ≠ 0 := by positivity
  unfold elasticity error factor numerator
  field_simp
  ring

theorem weight_nonneg (t : ℝ) : 0 ≤ weight t := by unfold weight; positivity

theorem factor_eq (he : 0 < ε) (t : ℝ) : factor ε t = (1-error ε t) * weight t := by
  unfold factor numerator weight error
  rcases le_or_gt t 0 with hn | hp
  · simp [Real.sqrt_eq_zero_of_nonpos hn]
  have hs := Real.sq_sqrt hp.le
  have hne : Real.sqrt t ≠ 0 := by positivity
  have ht : t^2+ε ≠ 0 := by positivity
  field_simp
  rw [hs]
  ring

theorem factor_range (he : 0 < ε) (t : ℝ) : factor ε t ∈ Icc 0 (weight t) := by
  rw [factor_eq he]
  obtain ⟨hl,hu⟩ := error_range he t
  exact ⟨mul_nonneg (by linarith) (weight_nonneg _),mul_le_of_le_one_left (weight_nonneg _) (by linarith)⟩

theorem factor_zero {t : ℝ} (h : t ≤ 0) : factor ε t = 0 := by
  simp [factor,numerator,Real.sqrt_eq_zero_of_nonpos h]

end
end SharpPeriods.Transport
