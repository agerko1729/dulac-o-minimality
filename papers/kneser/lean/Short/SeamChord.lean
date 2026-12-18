import Short.SeamGeometry
import Short.ConePoint

noncomputable section
namespace Short.Kneser.Seam
open Complex Set Filter MeasureTheory
open scoped Topology Interval
set_option autoImplicit false

variable {L : ℂ} {x y : ℝ}

theorem arg_chord (pt : IsUpperFixed L) (hx : -L.im ≤ x) (hy : y ≤ L.im) (hxy : x < y) :
    arg (exp (u L y) - exp (u L x)) = (y+x)/2 + Real.pi/2 ∧
    arg (exp (u L x) - exp (u L y)) = (y+x)/2 - Real.pi/2 := by
  let r := 2 * Real.exp L.re * Real.sin ((y-x)/2)
  let θ := (y+x)/2 + Real.pi/2
  have hs := Real.sin_pos_of_pos_of_lt_pi (show 0 < (y-x)/2 by linarith)
    (show (y-x)/2 < Real.pi by linarith [pt.lt_pi])
  have hr : 0 < r := by unfold r; positivity
  have hθ : 0 < θ ∧ θ < Real.pi := by
    unfold θ
    constructor <;> linarith [(im_bounds pt).2]
  have h : exp (u L y) - exp (u L x) =
      (r : ℂ) * (Complex.cos θ + Complex.sin θ * I) := by
    rw [← ofReal_cos, ← ofReal_sin]
    apply Complex.ext
    · simp only [sub_re,exp_re,u_re,u_im,mul_re,ofReal_re,ofReal_im,I_re,I_im,
        add_re,mul_zero,zero_mul,sub_zero,add_zero]
      dsimp only [r,θ]
      rw [← mul_sub,Real.cos_sub_cos,Real.cos_add,Real.sin_pi_div_two,Real.cos_pi_div_two]
      ring
    · simp only [sub_im,exp_im,u_re,u_im,mul_im,ofReal_re,ofReal_im,I_re,I_im,
        add_im,mul_zero,zero_mul,add_zero,zero_add,mul_one]
      dsimp only [r,θ]
      rw [← mul_sub,Real.sin_sub_sin,Real.sin_add,Real.sin_pi_div_two,Real.cos_pi_div_two]
      ring
  have hh : arg (exp (u L y) - exp (u L x)) = θ := by
    rw [h, arg_mul_cos_add_sin_mul_I hr ⟨by linarith [Real.pi_pos,hθ.1],hθ.2.le⟩]
  refine ⟨hh,?_⟩
  have hpos : 0 < (exp (u L y) - exp (u L x)).im := by
    rw [h,← ofReal_cos,← ofReal_sin]
    simpa only [im_ofReal_mul,add_im, mul_im,ofReal_re,ofReal_im,I_re,I_im,zero_add,add_zero,zero_mul,mul_one] using mul_pos hr (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2)
  rw [← neg_sub, arg_neg_eq_arg_sub_pi_iff.mpr (.inl hpos),hh]
  unfold θ
  ring

def endval (L : ℂ) (t y s : ℝ) : ℂ :=
  ⟨-L.re - Real.log ‖Seed.S (u L t - u L y)‖, s - (y+t)/2⟩

def prim (z w : ℂ) : ℂ := log (exp z - w) - log (exp w - z)

theorem prim_re {z w : ℂ} (h : exp z = z) (he : exp w ≠ z) :
    (prim z w).re = -w.re - Real.log ‖Seed.S (z-w)‖ := by
  have ha : exp w - z = -(exp w * ((z - w) * Seed.S (z - w))) := by
    rw [Seed.S_eq, mul_sub, ← exp_add,show w + (z-w) = z by ring,h]
    ring
  have hn := sub_ne_zero.mpr he
  rw [ha,neg_ne_zero, mul_ne_zero_iff, mul_ne_zero_iff] at hn
  rw [prim, sub_re, log_re, log_re,h,ha,norm_neg,norm_mul,norm_mul,norm_exp,
    Real.log_mul (Real.exp_ne_zero _) (mul_ne_zero (norm_ne_zero_iff.mpr hn.2.1)
      (norm_ne_zero_iff.mpr hn.2.2)), Real.log_mul (norm_ne_zero_iff.mpr hn.2.1)
      (norm_ne_zero_iff.mpr hn.2.2), Real.log_exp]
  ring

theorem prim_right (pt : IsUpperFixed L) (hy : y ∈ Ioo (-L.im) L.im) :
    prim (u L L.im) (u L y) = endval L L.im y Real.pi := by
  apply Complex.ext
  · exact prim_re (exp_u_right pt) (sub_ne_zero.mp (edge_sep₁ pt hy))
  have ha := (arg_chord pt hy.1.le le_rfl hy.2).2
  rw [exp_u_right pt] at ha
  have hb : arg (u L L.im - u L y) = Real.pi/2 :=
    arg_eq_pi_div_two_iff.mpr ⟨by simp, by simpa using hy.2⟩
  rw [prim, sub_im, log_im, log_im, exp_u_right pt,ha,hb]
  dsimp [endval]
  ring

theorem prim_left (pt : IsUpperFixed L) (hy : y ∈ Ioo (-L.im) L.im) :
    prim (u L (-L.im)) (u L y) = endval L (-L.im) y (-Real.pi) := by
  apply Complex.ext
  · exact prim_re (exp_u_left pt) (sub_ne_zero.mp (edge_sep₁ pt hy))
  have ha := (arg_chord pt le_rfl hy.2.le hy.1).1
  rw [exp_u_left pt] at ha
  have hb : arg (u L (-L.im) - u L y) = -(Real.pi/2) :=
    arg_eq_neg_pi_div_two_iff.mpr ⟨by simp, by simpa using hy.1⟩
  rw [prim, sub_im, log_im, log_im, exp_u_left pt,ha,hb]
  dsimp [endval]
  ring


end Short.Kneser.Seam
