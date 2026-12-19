module

public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

@[expose] public section

/-!
# The Legendre oval in §2.3 of the period paper

We justify both singular integrals by substitution. With the regular
angular variable we can differentiate under the integral twice and use
a total derivative to obtain the Picard–Fuchs equation.
-/

noncomputable section

open Set Real MeasureTheory Filter Topology

namespace SharpPeriods.Legendre

set_option autoImplicit false

/-- The complete elliptic integral of the first kind, with parameter `v`. -/
def K (v : ℝ) : ℝ := ∫ u in (0 : ℝ)..1, 1 / √((1 - u ^ 2) * (1 - v * u ^ 2))

/-- Integrate `q dx/y` along the two real sheets with the upper one oriented
from zero to `v`. Reversing direction cancels the minus sign on the lower one. -/
def oval (v q : ℝ) : ℝ :=
  (∫ x in (0 : ℝ)..v, q / √(x * (x - 1) * (x - v))) +
  (∫ x in v..(0 : ℝ), q / (-√(x * (x - 1) * (x - v))))

private def R (v t : ℝ) : ℝ := √(1 - v * sin t ^ 2)
private def F (v t : ℝ) : ℝ := 1 / R v t
private def G (v t : ℝ) : ℝ := sin t ^ 2 / (2 * R v t ^ 3)
private def H (v t : ℝ) : ℝ := 3 * sin t ^ 4 / (4 * R v t ^ 5)

theorem rad_pos {v : ℝ} (hv : v < 1) (t : ℝ) : 0 < 1 - v * sin t ^ 2 := by
  by_cases h : v < 0
  · exact sub_pos.mpr ((mul_nonpos_of_nonpos_of_nonneg h.le (sq_nonneg _)).trans_lt zero_lt_one)
  · have ht : sin t ^ 2 ≤ 1 := by nlinarith [sin_sq_add_cos_sq t, sq_nonneg (cos t)]
    nlinarith [mul_le_mul_of_nonneg_left ht (le_of_not_gt h)]

private theorem R_pos {v : ℝ} (hv : v < 1) (t : ℝ) : 0 < R v t :=
  sqrt_pos.mpr (rad_pos hv t)

private theorem R_cont : Continuous (fun x : ℝ × ℝ => R x.1 x.2) := by
  unfold R
  fun_prop

private theorem F_cont {v : ℝ} (hv : v < 1) : Continuous (F v) := by
  exact continuous_const.div (R_cont.comp (continuous_const.prodMk continuous_id))
    (fun t => (R_pos hv t).ne')

/-- A monotone substitution permitting singularities at either endpoint. -/
private theorem substitute {b : ℝ} {f f' g h : ℝ → ℝ} (hb : 0 ≤ b)
    (hf : Continuous f) (hd : ∀ t, HasDerivAt f (f' t) t)
    (hp : ∀ t ∈ Ioo 0 b, 0 ≤ f' t)
    (he : ∀ t ∈ Ioo 0 b, h t = f' t * g (f t))
    (hi : IntervalIntegrable h volume 0 b) :
    IntervalIntegrable g volume (f 0) (f b) ∧ (∫ t in f 0..f b, g t) = ∫ t in (0 : ℝ)..b, h t := by
  have hp' : ∀ t ∈ Ioo (min 0 b) (max 0 b), 0 ≤ f' t := by
    simpa [min_eq_left hb, max_eq_right hb] using hp
  have he' : EqOn h (fun t => f' t • (g ∘ f) t) (uIoo 0 b) := by
    rw [uIoo_of_le hb]
    exact he
  refine ⟨(intervalIntegral.integrable_deriv_smul_comp_iff_of_deriv_nonneg
    hf.continuousOn (fun t _ => hd t) hp').mp (hi.congr_uIoo he'), ?_⟩
  exact (intervalIntegral.integral_deriv_smul_comp_of_deriv_nonneg
    hf.continuousOn (fun t _ => hd t) hp').symm.trans (intervalIntegral.integral_congr_uIoo he'.symm)

/-- Remove the singularity at one with `u = sin t`. -/
theorem angular {v : ℝ} (hv : v < 1) :
    IntervalIntegrable (fun u : ℝ => 1 / √((1 - u ^ 2) * (1 - v * u ^ 2))) volume 0 1 ∧
    K v = ∫ t in (0 : ℝ)..π / 2, 1 / √(1 - v * sin t ^ 2) := by
  have hc (t : ℝ) (ht : t ∈ Ioo 0 (π / 2)) : 0 < cos t :=
    cos_pos_of_mem_Ioo ⟨by linarith [ht.1, pi_pos], ht.2⟩
  have he (t : ℝ) (ht : t ∈ Ioo 0 (π / 2)) :
      F v t = cos t * (1 / √((1 - sin t ^ 2) * (1 - v * sin t ^ 2))) := by
    rw [show 1 - sin t ^ 2 = cos t ^ 2 by linarith [sin_sq_add_cos_sq t],
      sqrt_mul (sq_nonneg _), sqrt_sq (hc t ht).le]
    change 1 / R v t = cos t * (1 / (cos t * R v t))
    field_simp [(R_pos hv t).ne', (hc t ht).ne']
  have hi := substitute (g := fun u : ℝ => 1 / √((1 - u ^ 2) * (1 - v * u ^ 2)))
    (by positivity : 0 ≤ π / 2) continuous_sin hasDerivAt_sin (fun t ht => (hc t ht).le)
    he ((F_cont hv).intervalIntegrable _ _)
  simpa only [sin_zero, sin_pi_div_two, K, F, R] using hi

/-- The substitution `x = v u²` on the upper sheet and the resulting period. -/
theorem oval_eq {v : ℝ} (hv : v ∈ Ioo 0 1) (q : ℝ) :
    IntervalIntegrable (fun x => q / √(x * (x - 1) * (x - v))) volume 0 v ∧
    oval v q = 4 * q * K v := by
  let g := fun x : ℝ => q / √(x * (x - 1) * (x - v))
  let h := fun u : ℝ => 2 * q * (1 / √((1 - u ^ 2) * (1 - v * u ^ 2)))
  have he (u : ℝ) (hu : u ∈ Ioo 0 1) : h u = 2 * v * u * g (v * u ^ 2) := by
    have hp := mul_pos hv.1 hu.1
    unfold g h
    rw [show v * u ^ 2 * (v * u ^ 2 - 1) * (v * u ^ 2 - v) =
      (v * u) ^ 2 * ((1 - u ^ 2) * (1 - v * u ^ 2)) by ring,
      sqrt_mul (sq_nonneg _), sqrt_sq hp.le]
    field_simp [hv.1.ne', hu.1.ne']
  have hd (u : ℝ) : HasDerivAt (fun t => v * t ^ 2) (2 * v * u) u :=
    (((hasDerivAt_id u).pow 2).const_mul v).congr_deriv (by simp; ring)
  have hi := substitute (b := 1) (g := g) (h := h) zero_le_one (by fun_prop) hd
    (fun u hu => (mul_pos (mul_pos (by norm_num) hv.1) hu.1).le)
    he ((angular hv.2).1.const_mul (2 * q))
  simp only [zero_pow (by decide : 2 ≠ 0), mul_zero, one_pow, mul_one] at hi
  refine ⟨hi.1, ?_⟩
  unfold oval
  simp only [div_neg, intervalIntegral.integral_neg, intervalIntegral.integral_symm 0 v, neg_neg]
  change (∫ x in (0 : ℝ)..v, g x) + (∫ x in (0 : ℝ)..v, g x) = _
  rw [hi.2]
  unfold h K
  rw [intervalIntegral.integral_const_mul]
  ring

private theorem G_cont (p : ℝ × ℝ) (hp : p.1 < 1) :
    ContinuousAt (fun x : ℝ × ℝ => G x.1 x.2) p := by
  have := R_pos hp p.2
  unfold G
  exact ((continuous_sin.comp continuous_snd).pow 2).continuousAt.div
    (continuous_const.mul (R_cont.pow 3)).continuousAt (by positivity)

private theorem H_cont (p : ℝ × ℝ) (hp : p.1 < 1) :
    ContinuousAt (fun x : ℝ × ℝ => H x.1 x.2) p := by
  have := R_pos hp p.2
  unfold H
  exact (continuous_const.mul ((continuous_sin.comp continuous_snd).pow 4)).continuousAt.div
    (continuous_const.mul (R_cont.pow 5)).continuousAt (by positivity)

private theorem continuous_slice {g : ℝ → ℝ → ℝ}
    (hg : ∀ p : ℝ × ℝ, p.1 < 1 → ContinuousAt (fun x : ℝ × ℝ => g x.1 x.2) p)
    {v : ℝ} (hv : v < 1) : Continuous (g v) :=
  continuous_iff_continuousAt.mpr fun t =>
    (hg (v, t) hv).comp (continuousAt_const.prodMk continuousAt_id)

/-- For the real and complex integrals, continuity of the partial derivative
gives a common dominating bound on a compact neighborhood times the angle interval. -/
theorem derive_angular_integral {𝕜 : Type*} [RCLike 𝕜] {D : Set 𝕜} (hD : IsOpen D)
    {f g : 𝕜 → ℝ → 𝕜} (hf : ∀ {v}, v ∈ D → Continuous (f v))
    (hg : ∀ p : 𝕜 × ℝ, p.1 ∈ D → ContinuousAt (fun x : 𝕜 × ℝ => g x.1 x.2) p)
    (hd : ∀ {v}, v ∈ D → ∀ t, HasDerivAt (fun u => f u t) (g v t) v)
    {v : 𝕜} (hv : v ∈ D) :
    HasDerivAt (fun u => ∫ t in (0 : ℝ)..π / 2, f u t) (∫ t in (0 : ℝ)..π / 2, g v t) v := by
  obtain ⟨s, hsc, hsi, hs'⟩ := exists_compact_subset hD hv
  have hs := mem_interior_iff_mem_nhds.mp hsi
  have hc : ContinuousOn (fun x : 𝕜 × ℝ => g x.1 x.2) (s ×ˢ uIcc 0 (π / 2)) :=
    fun p hp => (hg p (hs' hp.1)).continuousWithinAt
  have hgv : Continuous (g v) := continuous_iff_continuousAt.mpr fun t =>
    (hg (v, t) hv).comp (continuousAt_const.prodMk continuousAt_id)
  obtain ⟨B, hB⟩ := (hsc.prod isCompact_uIcc).exists_bound_of_continuousOn hc
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := f) (F' := g) (bound := fun _ => B) hs ?_ ((hf hv).intervalIntegrable _ _)
    hgv.aestronglyMeasurable ?_ intervalIntegrable_const ?_).2
  · filter_upwards [hs] with u hu
    exact (hf (hs' hu)).aestronglyMeasurable
  · exact Eventually.of_forall fun t ht u hu => hB (u, t) ⟨hu, uIoc_subset_uIcc ht⟩
  · exact Eventually.of_forall fun t _ u hu => hd (hs' hu) t

private theorem R_deriv {v : ℝ} (hv : v < 1) (t : ℝ) :
    HasDerivAt (fun u => R u t) (-sin t ^ 2 / (2 * R v t)) v := by
  have hd := ((hasDerivAt_const v 1).sub ((hasDerivAt_id v).mul_const (sin t ^ 2))).sqrt
    (rad_pos hv t).ne'
  simpa [R] using hd

private theorem F_deriv {v : ℝ} (hv : v < 1) (t : ℝ) :
    HasDerivAt (fun u => F u t) (G v t) v := by
  have hp := R_pos hv t
  refine ((hasDerivAt_const v 1).div (R_deriv hv t) hp.ne').congr_deriv ?_
  unfold G
  field_simp
  ring

private theorem G_deriv {v : ℝ} (hv : v < 1) (t : ℝ) :
    HasDerivAt (fun u => G u t) (H v t) v := by
  have hp := R_pos hv t
  refine ((hasDerivAt_const v (sin t ^ 2)).div (((R_deriv hv t).pow 3).const_mul 2)
    (show 2 * R v t ^ 3 ≠ 0 by positivity)).congr_deriv ?_
  unfold H
  simp only [Pi.pow_apply]
  field_simp
  ring

/-- The differential operator in the parameter is a total derivative in the angle. -/
private theorem exact_derivative {v : ℝ} (hv : v < 1) (t : ℝ) :
    HasDerivAt (fun x => -(sin x * cos x) / (4 * R v x ^ 3))
      (v * (1 - v) * H v t + (1 - 2 * v) * G v t - F v t / 4) t := by
  have hp := R_pos hv t
  have hR : HasDerivAt (R v) (-v * sin t * cos t / R v t) t := by
    have hd := ((hasDerivAt_const t 1).sub (((hasDerivAt_sin t).pow 2).const_mul v)).sqrt
      (rad_pos hv t).ne'
    refine hd.congr_deriv ?_
    unfold R
    simp only [Pi.pow_apply, Pi.sub_apply]
    ring
  have hs : R v t ^ 2 = 1 - v * sin t ^ 2 := sq_sqrt (rad_pos hv t).le
  have hc : cos t ^ 2 = 1 - sin t ^ 2 := by linarith [sin_sq_add_cos_sq t]
  refine (((hasDerivAt_sin t).mul (hasDerivAt_cos t)).neg.div ((hR.pow 3).const_mul 4)
    (show 4 * R v t ^ 3 ≠ 0 by positivity)).congr_deriv ?_
  unfold H G F
  simp only [Pi.pow_apply, Pi.mul_apply, Pi.neg_apply]
  field_simp
  ring_nf
  rw [show R v t ^ 4 = (R v t ^ 2) ^ 2 by ring,
    show R v t ^ 6 = (R v t ^ 2) ^ 3 by ring, hs, hc]
  ring

theorem K_pos {v : ℝ} (hv : v < 1) : 0 < K v := by
  rw [(angular hv).2]
  exact intervalIntegral.intervalIntegral_pos_of_pos ((F_cont hv).intervalIntegrable _ _)
    (fun t => one_div_pos.mpr (R_pos hv t)) (by positivity)

private theorem K_deriv {v : ℝ} (hv : v < 1) :
    HasDerivAt K (∫ t in (0 : ℝ)..π / 2, G v t) v := by
  apply (derive_angular_integral (D := Iio 1) isOpen_Iio F_cont G_cont F_deriv hv).congr_of_eventuallyEq
  filter_upwards [gt_mem_nhds hv] with u hu
  exact (angular hu).2

/-- The Picard–Fuchs equation for the integral itself. The two differentiability
assertions exclude use of the default value of `deriv` at a nondifferentiable point. -/
theorem picard_fuchs {v : ℝ} (hv : v < 1) :
    DifferentiableAt ℝ K v ∧ DifferentiableAt ℝ (deriv K) v ∧
    v * (1 - v) * deriv (deriv K) v + (1 - 2 * v) * deriv K v - K v / 4 = 0 := by
  have hd : HasDerivAt (deriv K) (∫ t in (0 : ℝ)..π / 2, H v t) v := by
    apply (derive_angular_integral (D := Iio 1) isOpen_Iio
      (continuous_slice G_cont) H_cont G_deriv hv).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds hv] with u hu
    exact (K_deriv hu).deriv
  refine ⟨(K_deriv hv).differentiableAt, hd.differentiableAt, ?_⟩
  have hF := ((F_cont hv).intervalIntegrable (μ := volume) 0 (π / 2)).div_const 4
  have hG := ((continuous_slice G_cont hv).intervalIntegrable (μ := volume) 0 (π / 2)).const_mul
    (1 - 2 * v)
  have hH := ((continuous_slice H_cont hv).intervalIntegrable (μ := volume) 0 (π / 2)).const_mul
    (v * (1 - v))
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => exact_derivative hv t)
    ((hH.add hG).sub hF)
  rw [intervalIntegral.integral_sub (hH.add hG) hF, intervalIntegral.integral_add hH hG,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_div] at he
  rw [hd.deriv, (K_deriv hv).deriv, (angular hv).2]
  simpa only [sin_zero, cos_pi_div_two, zero_mul, mul_zero, neg_zero, zero_div, sub_zero, F, R]
    using he

end SharpPeriods.Legendre
