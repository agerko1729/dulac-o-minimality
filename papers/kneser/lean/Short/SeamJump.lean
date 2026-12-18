import Short.SeamSlope
import Short.SeamBase
import Mathlib.Analysis.Complex.RealDeriv

/-! The two analytic continuations of the vertical Cauchy integral.
The singular part has primitive `-i log(±(u(t)-z))`. -/

noncomputable section
namespace Short.Kneser.Seam
open Set Metric Filter Complex MeasureTheory
open scoped Topology Interval
set_option autoImplicit false

def pole (L c z : ℂ) : ℂ := -I *
  (log (c * (u L L.im - z)) - log (c * (u L (-L.im) - z)))

def side (L : ℂ) (h : ℂ → ℂ) (c z : ℂ) : ℂ :=
  (↑(2*Real.pi) : ℂ)⁻¹ *
    ((∫ t in -L.im..L.im, dslope h (u L t) z) + h z * pole L c z)

variable {L c w : ℂ} {h : ℂ → ℂ}

theorem u_deriv (L : ℂ) (t : ℝ) : HasDerivAt (u L) I t := by
  rw [show u L = (fun t : ℝ ↦ (L.re : ℂ) + ↑t * I) from funext (u_eq L)]
  simpa using (((hasDerivAt_id t).ofReal_comp.mul_const I).const_add (L.re : ℂ))

theorem pole_integral (hc : c ≠ 0) (hs : ∀ t : ℝ, c * (u L t - w) ∈ slitPlane) :
    (∫ t in -L.im..L.im, (u L t - w)⁻¹) = pole L c w := by
  have hn (t : ℝ) : u L t - w ≠ 0 := by
    intro he
    simpa [he, slitPlane] using hs t
  have hd (t : ℝ) :
      HasDerivAt (fun x : ℝ ↦ -I * log (c*(u L x - w))) (u L t - w)⁻¹ t := by
    have ht := ((((u_deriv L t).sub_const w).const_mul c).clog_real (hs t)).const_mul (-I)
    convert ht using 1
    rw [mul_div_mul_left _ _ hc, div_eq_mul_inv, ← mul_assoc, neg_mul, I_mul_I, neg_neg, one_mul]
  have hi : IntervalIntegrable (fun t : ℝ ↦ (u L t - w)⁻¹) volume (-L.im) L.im :=
    ((u_cont L).sub continuous_const).inv₀ hn |>.intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd t) hi]
  unfold pole
  ring

theorem side_eq (hL : IsUpperFixed L) (hc : c ≠ 0)
    (hs : ∀ t : ℝ, c * (u L t - w) ∈ slitPlane)
    (hg : ContinuousOn (fun t ↦ h (u L t)) (Icc (-L.im) L.im)) :
    side L h c w = avg L (fun t ↦ h (u L t) * (u L t - w)⁻¹) := by
  have hn (t : ℝ) : u L t ≠ w := by
    intro he
    simpa [he, slitPlane] using hs t
  have hle : -L.im ≤ L.im := by linarith [hL.pos]
  have hi : Continuous (fun t ↦ (u L t - w)⁻¹) :=
    ((u_cont L).sub continuous_const).inv₀ (fun t ↦ sub_ne_zero.mpr (hn t))
  have he : (fun t ↦ dslope h (u L t) w) =
      (fun t ↦ (h (u L t) - h w) * (u L t - w)⁻¹) := by
    funext t
    rw [slope_swap, dslope_of_ne h (hn t), slope, vsub_eq_sub, smul_eq_mul, mul_comm]
  have hd : IntervalIntegrable (fun t ↦ dslope h (u L t) w) volume (-L.im) L.im := by
    rw [he]
    exact ((hg.sub continuousOn_const).mul hi.continuousOn).intervalIntegrable_of_Icc hle
  have hp : IntervalIntegrable (fun t ↦ h w * (u L t - w)⁻¹) volume (-L.im) L.im :=
    (continuous_const.mul hi).intervalIntegrable _ _
  unfold side avg
  rw [← pole_integral hc hs, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add hd hp]
  apply congrArg _
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  rw [congrFun he t]
  ring

theorem side_right (hL : IsUpperFixed L) (hw : L.re < w.re)
    (hg : ContinuousOn (fun t ↦ h (u L t)) (Icc (-L.im) L.im)) :
    side L h (-1) w = avg L (fun t ↦ h (u L t) * (u L t - w)⁻¹) := by
  apply side_eq hL (by norm_num) _ hg
  intro t
  left
  simpa using hw

theorem side_left (hL : IsUpperFixed L) (hw : w.re < L.re)
    (hg : ContinuousOn (fun t ↦ h (u L t)) (Icc (-L.im) L.im)) :
    side L h 1 w = avg L (fun t ↦ h (u L t) * (u L t - w)⁻¹) := by
  apply side_eq hL one_ne_zero _ hg
  intro t
  left
  simpa using hw

variable {s : ℝ}

theorem side_an (hL : IsUpperFixed L) (hs : s ∈ Ioo (-L.im) L.im)
    (hg : ContinuousOn (fun t ↦ h (u L t)) (Icc (-L.im) L.im))
    (han : AnalyticAt ℂ h (u L s)) (hc : c = 1 ∨ c = -1) :
    AnalyticAt ℂ (side L h c) (u L s) := by
  have hl (t : ℝ) (ht : t ≠ s) :
      AnalyticAt ℂ (fun z ↦ log (c*(u L t-z))) (u L s) := by
    have hb : c*(u L t - u L s) ∈ slitPlane := by
      right
      rcases hc with rfl | rfl
      · simpa using sub_ne_zero.mpr ht
      · simpa using sub_ne_zero.mpr ht.symm
    exact (analyticAt_const.mul (analyticAt_const.sub analyticAt_id)).clog hb
  have hp : AnalyticAt ℂ (pole L c) (u L s) :=
    analyticAt_const.mul ((hl _ hs.2.ne').sub (hl _ hs.1.ne))
  have he : -L.im ≤ L.im := by linarith [hL.pos]
  rw [← uIcc_of_le he] at hg
  exact analyticAt_const.mul ((dslope_integral_an (u_cont L) hg han).add (han.mul hp))

theorem log_diff (t s : ℝ) (ht : s < t) :
    log (u L t - u L s) - log (u L s - u L t) = Real.pi * I := by
  have he : u L t - u L s = (↑(t-s):ℂ) * I := by rw [u_eq, u_eq]; push_cast; ring
  rw [← neg_sub (u L t), he, ← mul_neg, log_ofReal_mul (sub_pos.mpr ht) I_ne_zero,
    log_ofReal_mul (sub_pos.mpr ht) (neg_ne_zero.mpr I_ne_zero), log_I, log_neg_I]
  ring

theorem pole_jump (hs : s ∈ Ioo (-L.im) L.im) :
    pole L 1 (u L s) - pole L (-1) (u L s) = (↑(2*Real.pi):ℂ) := by
  have h₁ := log_diff (L := L) L.im s hs.2
  have h₂ := log_diff (L := L) s (-L.im) hs.1
  simp only [pole, one_mul, neg_one_mul, neg_sub, ofReal_mul, ofReal_ofNat]
  linear_combination -I * h₁ - I * h₂ - 2 * (Real.pi:ℂ) * I_mul_I

theorem side_jump (hs : s ∈ Ioo (-L.im) L.im) :
    side L h 1 (u L s) - side L h (-1) (u L s) = h (u L s) := by
  have hn : (↑(2*Real.pi):ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.two_pi_pos.ne'
  unfold side
  rw [← mul_sub, add_sub_add_left_eq_sub, ← mul_sub, pole_jump hs,
    mul_comm (h _), inv_mul_cancel_left₀ hn]

end Short.Kneser.Seam
