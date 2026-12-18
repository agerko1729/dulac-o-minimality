import Short.ConeRegular

/-! A pointwise cone bound for the integral kernel. -/
noncomputable section
namespace Short.Kneser.Seam
open Set Complex
variable {L : ℂ}

theorem u_sq (L : ℂ) (t : ℝ) : ‖u L t‖^2 = L.re^2+t^2 := by
  rw [Complex.sq_norm,normSq_apply,u_re,u_im]
  ring

theorem L_sq (L : ℂ) : ‖L‖^2 = L.re^2+L.im^2 := by
  rw [Complex.sq_norm,normSq_apply]
  ring

theorem u_le {t : ℝ} (ht : t ∈ Icc (-L.im) L.im) : ‖u L t‖ ≤ ‖L‖ := by
  nlinarith only [u_sq L t,L_sq L,norm_nonneg L,
    mul_nonneg (sub_nonneg.mpr ht.2) (show 0 ≤ L.im+t by linarith only [ht.1])]

theorem u_lt {y : ℝ} (hy : y ∈ Ioo (-L.im) L.im) : ‖u L y‖ < ‖L‖ := by
  nlinarith only [u_sq L y,L_sq L,norm_nonneg L,
    mul_pos (sub_pos.mpr hy.2) (show 0 < L.im+y by linarith only [hy.1])]

theorem p_pos (pt : IsUpperFixed L) {y : ℝ} (hy : y ∈ Ioo (-L.im) L.im) :
    0 < (exp (u L y)).re-L.re := sub_pos.mpr
  (pt.re.exp_re (show u L y ∈ tile L.re from ⟨le_rfl,pt.radius ▸ u_lt hy⟩) rfl)

theorem q_pos {y : ℝ} (hy : y ∈ Ioo (-L.im) L.im) : 0 < (L.im^2-y^2)/2 := by
  nlinarith only [mul_pos (sub_pos.mpr hy.2) (show 0 < L.im+y by linarith only [hy.1])]

theorem norm_exp_u (pt : IsUpperFixed L) (t : ℝ) : ‖exp (u L t)‖ = ‖L‖ := by
  rw [norm_exp,u_re,pt.radius]

private theorem gap₁ (pt : IsUpperFixed L) {y : ℝ} (hy : y ∈ Ioo (-L.im) L.im) (t : ℝ) :
    exp (u L y) ≠ u L t := by
  intro he
  have hh := p_pos pt hy
  rw [he,u_re,sub_self] at hh
  exact lt_irrefl _ hh

private theorem gap₂ (pt : IsUpperFixed L) {y : ℝ} (hy : y ∈ Ioo (-L.im) L.im) (t : ℝ) :
    exp (u L t) ≠ u L y := by
  intro he
  exact (u_lt hy).ne (he ▸ norm_exp_u pt t)

private theorem re_div_sub {z w : ℂ} (hne : z ≠ w) :
    (z/(z-w)).re = 1/2 + ((‖z‖^2-‖w‖^2)/2)/‖z-w‖^2 := by
  have hpos : normSq (z-w) ≠ 0 := (normSq_pos.mpr (sub_ne_zero.mpr hne)).ne'
  simp only [div_re,Complex.sq_norm]
  field_simp
  simp only [normSq_apply,sub_re,sub_im]
  ring

theorem K_re (pt : IsUpperFixed L) {y t : ℝ}
    (hy : y ∈ Ioo (-L.im) L.im) (ht : t ∈ Icc (-L.im) L.im) :
    (K (u L t) (u L y)).re =
      ((exp (u L y)).re - L.re) / ‖exp (u L y)-u L t‖^2 +
      ((L.im^2-y^2)/2)/‖exp (u L t)-u L y‖^2 := by
  rw [K,add_re,add_re,neg_re,(H_chord pt ht ⟨hy.1.le,hy.2.le⟩).1,
    inv_re,← Complex.sq_norm,sub_re,u_re,re_div_sub (gap₂ pt hy t),
    norm_exp_u pt t,L_sq L,u_sq L y]
  ring

/-- Factor the two cross denominators at once. The difference of the
two edge parametrizations factors out, even on the diagonal. -/
theorem K_factor {z w : ℂ} (h₁ : exp w ≠ z) (h₂ : exp z ≠ w)
    (hzw : exp z = exp w → z = w) :
    K z w * (exp w-z) * (exp z-w) =
      (exp w-w) * (1 + exp z * (1-Seed.H (z-w)) + z * Seed.H (z-w)) := by
  have hp : (exp z-exp w)*(z-w)*Seed.H (z-w) = exp z*(z-w)-(exp z-exp w) := by
    by_cases he : exp z = exp w
    · rw [hzw he]; ring
    · have hz : z ≠ w := fun hh => he (congrArg exp hh)
      rw [H_eq' he]
      field_simp
  unfold K
  field_simp
  linear_combination hp

private theorem pair_bound {h : ℂ} (he : h.re = 1/2) (hi : |h.im| ≤ 0.26) :
    ‖h‖ ≤ 0.57 ∧ ‖1-h‖ ≤ 0.57 := by
  have hs := pow_le_pow_left₀ (abs_nonneg _) hi 2
  rw [sq_abs] at hs
  have h₁ := L_sq h
  have h₂ := L_sq (1-h)
  simp only [sub_re,sub_im,one_re,one_im,he] at h₁ h₂
  constructor <;> nlinarith only [h₁,h₂,hs]

private theorem numerator_bound (pt : IsUpperFixed L) {t y : ℝ}
    (ht : t ∈ Icc (-L.im) L.im) (hy : y ∈ Icc (-L.im) L.im) :
    ‖1 + exp (u L t) * (1-Seed.H (u L t-u L y)) + u L t * Seed.H (u L t-u L y)‖
      ≤ 8/3 := by
  let z := u L t
  let h := Seed.H (u L t-u L y)
  obtain ⟨he,hi⟩ := H_chord pt ht hy
  obtain ⟨ha,hb⟩ := pair_bound he hi
  have hc := (radius_bounds pt).2.le
  have h₁ := mul_le_mul ((u_le ht).trans hc) ha (norm_nonneg h) (by norm_num : (0:ℝ) ≤ 1.38)
  have h₂ := mul_le_mul hc hb (norm_nonneg (1-h)) (by norm_num : (0:ℝ) ≤ 1.38)
  calc
    _ ≤ ‖(1:ℂ)‖ + ‖exp z * (1-h)‖ + ‖z*h‖ :=
      (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    _ = 1 + ‖L‖ * ‖1-h‖ + ‖z‖ * ‖h‖ := by rw [norm_one,norm_mul,norm_mul,norm_exp_u pt]
    _ ≤ 8/3 := by
      dsimp only [z,h] at h₁ h₂ ⊢
      linarith only [h₁,h₂]

private theorem cone_arithmetic {A B N D p q : ℝ} (ha : 0 < A) (hb : 0 < B)
    (hp : 0 < p) (hq : 0 < q) (hD : D^2 ≤ (5/4)^2*p*q)
    (hN : N*A*B ≤ D*(8/3)) :
    N ≤ (5/3)*(p/A^2 + q/B^2) := by
  let X := p * B / A
  let Y := q * A / B
  have hx : 0 < X := by unfold X; positivity
  have hy : 0 < Y := by unfold Y; positivity
  have hxy : X*Y = p*q := by unfold X Y; field_simp
  have hd : D ≤ (5/8)*(X+Y) := by
    nlinarith only [hD,hxy,sq_nonneg (X-Y),hx,hy]
  have hsum : (p/A^2 + q/B^2) * A * B = X+Y := by
    unfold X Y
    field_simp
  apply (mul_le_mul_iff_of_pos_right ha).mp
  apply (mul_le_mul_iff_of_pos_right hb).mp
  linarith only [hd,hN,hsum]

/-- The pointwise cone estimate implies contraction after integrating
the real part of the kernel. -/
theorem K_bound (pt : IsUpperFixed L) {y t : ℝ}
    (hy : y ∈ Ioo (-L.im) L.im) (ht : t ∈ Icc (-L.im) L.im) :
    ‖K (u L t) (u L y)‖ ≤ (5/3 : ℝ) * (K (u L t) (u L y)).re := by
  let z := u L t
  let w := u L y
  have h₁ : exp w ≠ z := gap₁ pt hy t
  have h₂ : exp z ≠ w := gap₂ pt hy t
  have h₃ : exp z = exp w → z = w := by
    intro he
    have ht' : -Real.pi < z.im ∧ z.im ≤ Real.pi := by
      change -Real.pi < t ∧ t ≤ Real.pi
      constructor <;> linarith [ht.1,ht.2,pt.lt_pi]
    have hy' : -Real.pi < w.im ∧ w.im ≤ Real.pi := by
      change -Real.pi < y ∧ y ≤ Real.pi
      constructor <;> linarith [hy.1,hy.2,pt.lt_pi]
    simpa only [log_exp ht'.1 ht'.2,log_exp hy'.1 hy'.2] using congrArg log he
  have hc := congrArg norm (K_factor h₁ h₂ h₃)
  rw [norm_mul,norm_mul,norm_mul] at hc
  have hn := hc.trans_le (mul_le_mul_of_nonneg_left
    (numerator_bound pt ht ⟨hy.1.le,hy.2.le⟩) (norm_nonneg (exp w-w)))
  rw [K_re pt hy ht]
  exact cone_arithmetic (norm_pos_iff.mpr (sub_ne_zero.mpr h₁))
    (norm_pos_iff.mpr (sub_ne_zero.mpr h₂)) (p_pos pt hy) (q_pos hy)
    (displacement pt ⟨hy.1.le,hy.2.le⟩) hn

end Short.Kneser.Seam
