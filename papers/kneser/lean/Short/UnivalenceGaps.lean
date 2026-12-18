import Short.UnivalenceScaled

noncomputable section
namespace Short.Kneser.Seam
open Set Filter Function Complex
open scoped Topology

variable {α : Type*} {l : Filter α} {r : α → ℝ} {v : α → ℂ}
  {w L c : ℂ} {F : ℂ → ℂ}

def dotL (L w : ℂ) : ℝ := w.re * L.re + w.im * L.im

def gapL (L : ℂ) (r : ℝ) (v : ℂ) :=
  -(2 * dotL L v + r * ‖v‖^2) / (‖L‖ + ‖center L r v‖)

theorem gapL_eq (pt : IsUpperFixed L) (r : ℝ) (v : ℂ) :
    ‖L‖ - ‖center L r v‖ = r * gapL L r v := by
  have hp : 0 < ‖L‖ := by rw [pt.radius]; positivity
  rw [gapL,← mul_div_assoc,eq_div_iff (by positivity)]
  rw [show (‖L‖ - ‖center L r v‖) * (‖L‖ + ‖center L r v‖) = ‖L‖^2 - ‖center L r v‖^2 by ring]
  simp only [Complex.sq_norm,Complex.normSq_apply,center,dotL,add_re,smul_re,add_im,smul_im,smul_eq_mul]
  ring

theorem gapL_lim (pt : IsUpperFixed L) (hr : Tendsto r l (𝓝[>] 0)) (hv : Tendsto v l (𝓝 w)) :
    Tendsto (fun n => gapL L (r n) (v n)) l (𝓝 (gapL L 0 w)) := by
  have hp : 0 < ‖L‖ := by rw [pt.radius]; positivity
  have ht : Continuous (fun p : ℝ × ℂ => gapL L p.1 p.2) := by
    unfold gapL dotL center
    apply Continuous.div
    · fun_prop
    · fun_prop
    · intro x; positivity
  have he := (ht.tendsto (0,w)).comp ((hr.mono_right nhdsWithin_le_nhds).prodMk_nhds hv)
  simpa only [Function.comp_def] using he

theorem gapL_pos (pt : IsUpperFixed L) (hw : dotL L w < 0) : 0 < gapL L 0 w := by
  have hp : 0 < ‖L‖ := by rw [pt.radius]; positivity
  unfold gapL
  exact div_pos (by simp; linarith) (by positivity)

theorem center_re (L : ℂ) (r : ℝ) (v : ℂ) :
    (center L r v).re - L.re = r * v.re := by simp [center]

theorem EndBound.right_scaled (hb : EndBound L F c) (pt : IsUpperFixed L)
    (hr : Tendsto r l (𝓝[>] 0)) (hv : Tendsto v l (𝓝 w)) (hw : dotL L w < 0) :
    Tendsto (fun n => max 0 (v n).re • (qlog (r n) • F (center L (r n) (v n)) - c))
      l (𝓝 0) := by
  have hne : w ≠ 0 := by rintro rfl; simp [dotL] at hw
  have hp := gapL_pos pt hw
  have hd := gapL_lim pt hr hv
  have hm : Tendsto (fun n => max 0 (v n).re) l (𝓝 (max 0 w.re)) :=
    tendsto_const_nhds.max ((continuous_re.tendsto w).comp hv)
  apply hb.scaled hr hv hne hm hv.norm (hm.mul (hv.norm.div hd hp.ne'))
  filter_upwards [hr.eventually eventually_mem_nhdsWithin,hd.eventually (Ioi_mem_nhds hp)]
    with n hn hpn
  change 0 < r n at hn
  change 0 < gapL L (r n) (v n) at hpn
  by_cases he : (v n).re ≤ 0
  · exact .inl (max_eq_left he)
  have he' := lt_of_not_ge he
  have h1 := center_re L (r n) (v n)
  have h2 := gapL_eq pt (r n) (v n)
  dsimp only [Pi.div_apply]
  rw [max_eq_right he'.le]
  right
  refine ⟨he',⟨sub_pos.mp (h1.symm ▸ mul_pos hn he'),sub_pos.mp (h2.symm ▸ mul_pos hn hpn)⟩,?_,?_⟩
  · rw [norm_center L hn,h1,mul_div_mul_left _ _ hn.ne',mul_div_cancel₀ _ he'.ne']
  · rw [norm_center L hn,h2,mul_div_mul_left _ _ hn.ne']

def changeDir (G : ℂ → ℂ) (L : ℂ) (r : ℝ) (v : ℂ) := v * dslope G L (center L r v)

theorem changeDir_eq {G : ℂ → ℂ} (he : G L = L) (r : ℝ) (v : ℂ) :
    center L r (changeDir G L r v) = G (center L r v) := by
  have h := sub_smul_dslope G L (center L r v)
  rw [he,show center L r v - L = r • v by simp [center],smul_assoc] at h
  change r • changeDir G L r v = _ at h
  rw [center,h,add_sub_cancel]

theorem changeDir_lim {G : ℂ → ℂ} {a : ℂ} (hd : HasDerivAt G a L)
    (hr : Tendsto r l (𝓝[>] 0)) (hv : Tendsto v l (𝓝 w)) :
    Tendsto (fun n => changeDir G L (r n) (v n)) l (𝓝 (w*a)) := by
  have h := (continuousAt_dslope_same.mpr hd.differentiableAt).tendsto
  rw [dslope_same,hd.deriv] at h
  exact hv.mul (h.comp (center_lim hr hv))

theorem EndBound.left_scaled (hb : EndBound L F c) (pt : IsUpperFixed L)
    (hr : Tendsto r l (𝓝[>] 0)) (hv : Tendsto v l (𝓝 w)) (hw : 0 < (w * L).re) :
    Tendsto (fun n => max 0 (-(v n).re) • (qlog (r n) • F (exp (center L (r n) (v n))) - c))
      l (𝓝 0) := by
  let u := fun n => changeDir exp L (r n) (v n)
  let z := fun n => center L (r n) (v n)
  let d := fun n => dslope Real.exp L.re (z n).re
  have hu : Tendsto u l (𝓝 (w*L)) := by
    simpa only [pt.fixed] using changeDir_lim (hasDerivAt_exp L) hr hv
  have hre : Tendsto (fun n => (u n).re) l (𝓝 (w*L).re) := (continuous_re.tendsto _).comp hu
  have hd : Tendsto d l (𝓝 (Real.exp L.re)) := by
    have h := (continuousAt_dslope_same.mpr (Real.hasDerivAt_exp L.re).differentiableAt).tendsto
    rw [dslope_same,(Real.hasDerivAt_exp L.re).deriv] at h
    exact h.comp ((continuous_re.tendsto _).comp (center_lim hr hv))
  have hm : Tendsto (fun n => max 0 (-(v n).re)) l (𝓝 (max 0 (- w.re))) :=
    tendsto_const_nhds.max ((continuous_re.tendsto w).comp hv).neg
  have heq (n) : center L (r n) (u n) = exp (z n) := changeDir_eq pt.fixed _ _
  change Tendsto (fun n => _ • (qlog (r n) • F (exp (z n)) - c)) l (𝓝 0)
  simp_rw [← heq]
  have hp := Real.exp_pos L.re
  apply hb.scaled hr hu (end_nonzero hw) hm (hm.mul (hu.norm.div hre hw.ne')) (hu.norm.div hd hp.ne')
  filter_upwards [hr.eventually eventually_mem_nhdsWithin,hre.eventually (Ioi_mem_nhds hw),
    hd.eventually (Ioi_mem_nhds hp)] with n hn hu hd
  change 0 < r n at hn
  change 0 < (u n).re at hu
  change 0 < d n at hd
  by_cases he : -(v n).re ≤ 0
  · exact .inl (max_eq_left he)
  have he' := lt_of_not_ge he
  have h1 := center_re L (r n) (u n)
  have h2 : ‖L‖ - ‖center L (r n) (u n)‖ = r n * (-(v n).re * d n) := by
    rw [heq,norm_exp,pt.radius]
    have h := sub_smul_dslope Real.exp L.re (z n).re
    change ((z n).re - L.re) * d n = _ at h
    rw [show (z n).re - L.re = r n * (v n).re from center_re _ _ _] at h
    linarith
  dsimp only [Pi.div_apply]
  rw [max_eq_right he'.le]
  right
  refine ⟨he',⟨sub_pos.mp (h1.symm ▸ mul_pos hn hu),
    sub_pos.mp (h2.symm ▸ mul_pos hn (mul_pos he' hd))⟩,?_,?_⟩
  · rw [norm_center L hn,h1,mul_div_mul_left _ _ hn.ne']
  · rw [norm_center L hn,h2,mul_div_mul_left _ _ hn.ne',← div_div,← mul_div_assoc,
      mul_div_cancel₀ _ he'.ne']

end Short.Kneser.Seam
