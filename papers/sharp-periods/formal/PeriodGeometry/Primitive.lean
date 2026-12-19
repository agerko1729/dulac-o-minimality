module

public import PeriodGeometry.Rays
public import PeriodGeometry.Translate
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

/-!
# Primitives with holomorphic parameters

Integrate along the straight segment from the coordinate
hyperplane. Joint analyticity follows by integrating translates
with one extra complex parameter. The derivative is obtained
by the real fundamental theorem of calculus on the segment.
-/

noncomputable section

set_option autoImplicit false

open SharpLN.LN Set MeasureTheory Filter
open scoped Topology

namespace SharpPeriods.Horizontal

variable {n : ℕ} (j : Fin n) (f : Space n → ℂ)

def lineMean (x : Space n) := ∫ t : ℝ in 0..1, f (ray j x t)

def primitive (x : Space n) := x j * lineMean j f x

theorem primitive_zero {x : Space n} (hx : x j = 0) : primitive j f x = 0 := by
  simp [primitive,hx]

theorem lineMean_zero {x : Space n} (hx : x j = 0) : lineMean j f x = f x := by
  have he (t : ℂ) : ray j x t = x := by
    unfold ray
    rw [hx,mul_zero,← hx,Function.update_eq_self]
  simp [lineMean,he]

theorem primitive_scale (x : Space n) (a : ℝ) :
    primitive j f (ray j x a) = x j * ∫ t : ℝ in 0..a, f (ray j x t) := by
  have he := intervalIntegral.smul_integral_comp_mul_right (a := 0) (b := 1)
    (fun t : ℝ => f (ray j x t)) a
  simp only [Complex.ofReal_mul,zero_mul,one_mul,Complex.real_smul] at he
  simp only [primitive,lineMean,ray_ray,ray_eval]
  rw [mul_comm (a : ℂ),mul_assoc,he]

variable {j f} {U : Set (Space n)} (hs : Stable j U) (hf : AnalyticOnNhd ℂ f U)

include hs hf in
theorem lineMean_analytic : AnalyticOnNhd ℂ (lineMean j f) U := by
  intro x hx
  let g := fun p : Space n × ℂ => f (ray j p.1 p.2)
  let u := fun t : ℝ => (x,(t : ℂ))
  have hu : Continuous u := continuous_const.prodMk Complex.continuous_ofReal
  have ha (t : ℝ) (ht : t ∈ Icc 0 1) : AnalyticAt ℂ g (u t) :=
    (hf _ (hs x hx t ht)).comp (f := fun p : Space n × ℂ => ray j p.1 p.2) (ray_analytic j x t)
  have hh := SeriesIntegral.compact_translate isCompact_Icc hu ha
  let b := fun y : Space n => (y-x,(0 : ℂ))
  have hb : AnalyticAt ℂ b x := (analyticAt_id.sub analyticAt_const).prod analyticAt_const
  have h0 : b x = 0 := by simp [b]
  rw [← h0] at hh
  have he (t : ℝ) (y : Space n) : u t+b y = (y,(t : ℂ)) := by simp [u,b]
  unfold lineMean
  simpa only [Function.comp_def,he,g,intervalIntegral.integral_of_le zero_le_one,
    integral_Icc_eq_integral_Ioc] using hh.comp hb

include hs hf in
theorem primitive_analytic : AnalyticOnNhd ℂ (primitive j f) U :=
  fun x hx => (proj_analytic j x).mul (lineMean_analytic hs hf x hx)

include hs hf in
theorem direction_primitive {x : Space n} (hx : x ∈ U) : direction j (primitive j f) x = f x := by
  by_cases h0 : x j = 0
  · unfold primitive
    rw [direction_mul (proj_analytic j x).differentiableAt (lineMean_analytic hs hf x hx).differentiableAt,
      direction_proj, lineMean_zero _ _ h0, h0, one_mul, zero_mul, add_zero]
  have hd := path_deriv j x (t := 1)
    (show DifferentiableAt ℂ (primitive j f) (ray j x (↑(1 : ℝ) : ℂ)) by
      simpa using (primitive_analytic hs hf x hx).differentiableAt)
  simp only [Complex.ofReal_one,ray_one,primitive_scale] at hd
  let g := fun t : ℝ => f (ray j x t)
  let V := (fun t : ℝ => ray j x t) ⁻¹' {y | AnalyticAt ℂ f y}
  have hv : IsOpen V := (isOpen_analyticAt ℂ f).preimage (path_continuous j x)
  have hg : ∀ t ∈ V, ContinuousAt g t :=
    fun _ ht => ht.continuousAt.comp (f := fun t : ℝ => ray j x t) (path_continuous j x).continuousAt
  have h1 : (1 : ℝ) ∈ V := by simpa [V] using hf x hx
  have hi : IntervalIntegrable g volume 0 1 :=
    (hs.path hf hx).intervalIntegrable_of_Icc zero_le_one
  have he := (intervalIntegral.integral_hasDerivAt_right hi
    (ContinuousAt.stronglyMeasurableAtFilter hv hg _ h1) (hg _ h1)).const_mul (x j)
  have hh := hd.unique he
  simp only [g,Complex.ofReal_one,ray_one] at hh
  exact mul_right_cancel₀ h0 (hh.trans (mul_comm _ _))

/-- Every holomorphic function is recovered from the slice
initial value and the primitive of its derivative. -/
theorem primitive_direction (hs : Stable j U) (hf : AnalyticOnNhd ℂ f U) {x : Space n}
    (hx : x ∈ U) : primitive j (direction j f) x = f x - f (ray j x 0) := by
  have hd : AnalyticOnNhd ℂ (direction j f) U := fun y hy => direction_analytic (hf y hy) j
  have hi : IntervalIntegrable (fun t : ℝ => direction j f (ray j x t) * x j) volume 0 1 :=
    ((hs.path hd hx).mul continuousOn_const).intervalIntegrable_of_Icc zero_le_one
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    (f := fun t : ℝ => f (ray j x t))
    (fun t ht => path_deriv j x (hf _ (hs x hx t (by simpa using ht))).differentiableAt) hi
  rw [intervalIntegral.integral_mul_const] at h
  simpa only [Complex.ofReal_zero,Complex.ofReal_one,ray_one,
    primitive,lineMean,mul_comm] using h

end SharpPeriods.Horizontal