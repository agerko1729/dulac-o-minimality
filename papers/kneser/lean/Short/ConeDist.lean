import Short.ConePoint
import Short.SeamBase

/-! Compare the displacement of the straight edge by exp with its
horizontal displacement and its distance from the circular edge. -/
noncomputable section
namespace Short.Kneser.Seam
open Set Real

variable {L : ℂ}

theorem cos_endpoint (pt : IsUpperFixed L) : ‖L‖ * cos L.im = L.re := by
  simpa only [pt.radius,Complex.exp_re] using congrArg Complex.re pt.fixed

theorem sin_endpoint (pt : IsUpperFixed L) : ‖L‖ * sin L.im = L.im := by
  simpa only [pt.radius,Complex.exp_im] using congrArg Complex.im pt.fixed

private theorem chord {S : Set ℝ} {g : ℝ → ℝ} (hg : ConcaveOn ℝ S g)
    (h0 : 0 ∈ S) {b t : ℝ} (hb : b ∈ S) (ht : t ∈ Icc (0 : ℝ) 1) :
    (1-t) * g 0 + t * g b ≤ g (t*b) := by
  simpa only [smul_eq_mul,mul_zero,zero_add] using
    hg.2 h0 hb (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)

theorem sin_chord {b y : ℝ} (hb : 0 < b) (hb' : b < π) (hy : y ∈ Icc 0 b) :
    y * sin b ≤ b * sin y := by
  have ht : y/b ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hy.1 hb.le,(div_le_one hb).mpr hy.2⟩
  have hh := chord strictConcaveOn_sin_Icc.concaveOn ⟨le_rfl,pi_pos.le⟩
    ⟨hb.le,hb'.le⟩ ht
  rw [sin_zero,mul_zero,zero_add,div_mul_cancel₀ _ hb.ne',div_mul_eq_mul_div,
    div_le_iff₀ hb] at hh
  linarith only [hh]

private theorem slope_nonneg (pt : IsUpperFixed L) {y : ℝ} (hy : y ∈ Icc 0 L.im) :
    1 ≤ ‖L‖ * cos y + 0.52 * (‖L‖ * sin y) := by
  let t := y/L.im
  have ht : t ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hy.1 pt.pos.le,(div_le_one pt.pos).mpr hy.2⟩
  have he : t * L.im = y := div_mul_cancel₀ _ pt.pos.ne'
  have hsin := chord strictConcaveOn_sin_Icc.concaveOn ⟨le_rfl,pi_pos.le⟩
    ⟨pt.pos.le,pt.lt_pi.le⟩ ht
  have hcos := chord strictConcaveOn_cos_Icc.concaveOn
    (show (0:ℝ) ∈ Icc (-(π/2)) (π/2) by constructor <;> linarith [pi_pos])
    (show L.im ∈ Icc (-(π/2)) (π/2) from ⟨by linarith [pt.pos,pi_pos],(im_bounds pt).2.le⟩) ht
  rw [he,sin_zero,mul_zero,zero_add] at hsin
  rw [he,cos_zero,mul_one] at hcos
  have hs := mul_le_mul_of_nonneg_left hsin (norm_nonneg L)
  have hc := mul_le_mul_of_nonneg_left hcos (norm_nonneg L)
  rw [mul_left_comm,sin_endpoint pt] at hs
  rw [mul_add,mul_left_comm ‖L‖ t,cos_endpoint pt] at hc
  have h0 : 1 ≤ ‖L‖ := by linarith only [(radius_bounds pt).1]
  have hb : 1 ≤ L.re + 0.52 * L.im := by linarith only [(re_bounds pt).1,(im_bounds pt).1]
  linarith only [hs,hc,mul_le_mul_of_nonneg_left h0 (sub_nonneg.mpr ht.2),
    mul_le_mul_of_nonneg_left hb ht.1]

private theorem vertical (pt : IsUpperFixed L) {y : ℝ} (hy : y ∈ Icc 0 L.im) :
    0 ≤ ‖L‖ * sin y - y ∧ ‖L‖ * sin y - y ≤ 0.52 * (‖L‖ * cos y - L.re) := by
  constructor
  · have hs := mul_le_mul_of_nonneg_left (sin_chord pt.pos pt.lt_pi hy) (norm_nonneg L)
    rw [mul_left_comm ‖L‖ y,sin_endpoint pt,mul_comm y,mul_left_comm ‖L‖ L.im] at hs
    exact sub_nonneg.mpr ((mul_le_mul_iff_of_pos_left pt.pos).mp hs)
  let f := fun x => ‖L‖ * sin x - x - 0.52 * (‖L‖ * cos x - L.re)
  have hd (x : ℝ) : HasDerivAt f (‖L‖ * cos x - 1 - 0.52 * (‖L‖ * -sin x)) x :=
    (((hasDerivAt_sin x).const_mul ‖L‖).sub (hasDerivAt_id x)).sub
      ((((hasDerivAt_cos x).const_mul ‖L‖).sub_const L.re).const_mul 0.52)
  have hm : MonotoneOn f (Icc 0 L.im) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun x _ => (hd x).continuousAt.continuousWithinAt)
      (fun x _ => (hd x).differentiableAt.differentiableWithinAt)
    intro x hx
    rw [(hd x).deriv]
    linarith only [slope_nonneg pt (interior_subset hx)]
  have hh := hm hy ⟨pt.pos.le,le_rfl⟩ hy.2
  simp only [f,cos_endpoint pt,sin_endpoint pt,sub_self,mul_zero] at hh
  linarith only [hh]

private theorem cos_chord {b y : ℝ} (hb : 0 < b) (hb' : b < π) (hy : y ∈ Icc 0 b) :
    y^2 * (1 - cos b) ≤ b^2 * (1 - cos y) := by
  have hh := sin_chord (b:=b/2) (y:=y/2) (by linarith) (by linarith)
    ⟨by linarith [hy.1],by linarith [hy.2]⟩
  have he (x : ℝ) : 1-cos x = 2*(sin (x/2))^2 := by
    nth_rw 1 [show x = 2*(x/2) by ring, cos_two_mul]
    linarith only [sin_sq_add_cos_sq (x/2)]
  have hs := pow_le_pow_left₀ (mul_nonneg (by linarith [hy.1] : 0 ≤ y/2)
    (sin_pos_of_pos_of_lt_pi (by linarith : 0 < b/2) (by linarith)).le) hh 2
  rw [he b,he y]
  nlinarith only [hs]

private theorem horizontal (pt : IsUpperFixed L) {y : ℝ} (hy : y ∈ Icc 0 L.im) :
    ‖L‖ * cos y - L.re ≤ 1.21*((L.im^2-y^2)/2) := by
  have hr := mul_le_mul_of_nonneg_left (cos_chord pt.pos pt.lt_pi hy) (norm_nonneg L)
  rw [mul_left_comm ‖L‖ (y^2),mul_sub,mul_one,cos_endpoint pt] at hr
  have hp : ‖L‖ - L.re ≤ 1.21*(L.im^2/2) := by
    nlinarith only [(radius_bounds pt).2,(re_bounds pt).1,(im_bounds pt).1]
  have hq := mul_le_mul_of_nonneg_right hp
    (sub_nonneg.mpr (pow_le_pow_left₀ hy.1 hy.2 2))
  apply (mul_le_mul_iff_of_pos_left (pow_pos pt.pos 2)).mp
  nlinarith only [hr,hq]


/-- The distance between corresponding boundary points is at most
five quarters times the geometric mean of the two real kernel numerators. -/
theorem displacement (pt : IsUpperFixed L) {y : ℝ} (hy : y ∈ Icc (-L.im) L.im) :
    ‖Complex.exp (u L y)-u L y‖^2 ≤
      (5/4 : ℝ)^2 * ((Complex.exp (u L y)).re-L.re) * ((L.im^2-y^2)/2) := by
  have H (t : ℝ) (ht : t ∈ Icc 0 L.im) :
      (‖L‖ * cos t - L.re)^2 + (‖L‖ * sin t - t)^2 ≤
        (5/4 : ℝ)^2 * (‖L‖ * cos t-L.re) * ((L.im^2-t^2)/2) := by
    obtain ⟨h₀,h₁⟩ := vertical pt ht
    have h₂ := horizontal pt ht
    have hp : 0 ≤ ‖L‖ * cos t - L.re := by linarith only [h₀,h₁]
    have hv := pow_le_pow_left₀ h₀ h₁ 2
    have hw := mul_le_mul_of_nonneg_left h₂ hp
    nlinarith only [hv,hw,sq_nonneg (‖L‖ * cos t - L.re)]
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp only [Complex.sub_re,Complex.sub_im,Complex.exp_re,Complex.exp_im,u_re,u_im,← pt.radius]
  rcases le_total 0 y with hy'|hy'
  · nlinarith only [H y ⟨hy',hy.2⟩]
  · have hh := H (-y) ⟨by linarith,by linarith [hy.1]⟩
    rw [cos_neg,sin_neg] at hh
    nlinarith only [hh]

end Short.Kneser.Seam
