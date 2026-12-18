import Short.ConeProfile
import Short.ConeLogIntegral

/-! The leading logarithmic term of the Abel integral at the upper vertex. -/
noncomputable section
namespace Short.Kneser.Seam
open Set Filter MeasureTheory Complex
open scoped Topology Interval
variable {L : ℂ} {g : ℂ → ℂ}

private theorem gaps (pt : IsUpperFixed L) (z : ℂ) (t : ℝ) :
    z.re - L.re ≤ ‖u L t-z‖ ∧ ‖L‖-‖z‖ ≤ ‖exp (u L t)-z‖ := by
  constructor
  · have h := (le_abs_self (z-u L t).re).trans (abs_re_le_norm (z-u L t))
    simpa only [sub_re,u_re,norm_sub_rev z] using h
  · simpa only [norm_exp_u pt] using norm_sub_norm_le (exp (u L t)) z

private theorem density_cont (pt : IsUpperFixed L)
    (hg : ContinuousOn (fun t => g (u L t)) (Icc (-L.im) L.im))
    {z : ℂ} (hz : z ∈ interiorTile L) : ContinuousOn (density L g z) (Icc (-L.im) L.im) := by
  have he := continuous_exp.comp (u_cont L)
  unfold density
  apply continuousOn_const.mul
  apply hg.mul
  apply ContinuousOn.add
  · apply ((u_cont L).sub continuous_const).continuousOn.inv₀
    exact fun t _ => norm_pos_iff.mp ((sub_pos.mpr hz.1).trans_le (gaps pt z t).1)
  · apply he.continuousOn.div (he.sub continuous_const).continuousOn
    exact fun t _ => norm_pos_iff.mp ((sub_pos.mpr hz.2).trans_le (gaps pt z t).2)

private theorem density_bound (pt : IsUpperFixed L)
    (hg : ContinuousOn (fun t => g (u L t)) (Icc (-L.im) L.im)) :
    ∃ P ≥ (0:ℝ), ∀ z ∈ interiorTile L, ∀ t ∈ Icc (-L.im) L.im,
      ‖density L g z t‖ ≤ P * ((z.re-L.re)⁻¹ + (‖L‖-‖z‖)⁻¹) := by
  let c : ℂ := (↑(2*Real.pi) : ℂ)⁻¹
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((show ContinuousOn (fun _ : ℝ => c) (Icc (-L.im) L.im) from continuousOn_const).mul hg)
  have hp : 0 ≤ C := (norm_nonneg _).trans (hC L.im ⟨edge_le pt,le_rfl⟩)
  have hR : 1 ≤ ‖L‖ := by linarith only [(radius_bounds pt).1]
  refine ⟨C*‖L‖,mul_nonneg hp (norm_nonneg L),fun z hz t ht => ?_⟩
  have h₁ := (gaps pt z t).1
  have h₂ := (gaps pt z t).2
  have ha := sub_pos.mpr hz.1
  have hb := sub_pos.mpr hz.2
  have he : ‖(u L t-z)⁻¹‖ ≤ ‖L‖*(z.re-L.re)⁻¹ := by
    rw [norm_inv]
    calc
      _ ≤ (z.re-L.re)⁻¹ := inv_anti₀ ha h₁
      _ ≤ _ := le_mul_of_one_le_left (inv_nonneg.mpr ha.le) hR
  have he' : ‖exp (u L t)/(exp (u L t)-z)‖ ≤ ‖L‖*(‖L‖-‖z‖)⁻¹ := by
    rw [norm_div,norm_exp_u pt,div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ hb h₂) (norm_nonneg L)
  have hsum := (norm_add_le ((u L t-z)⁻¹) (exp (u L t)/(exp (u L t)-z))).trans
    (add_le_add he he')
  unfold density
  rw [←mul_assoc,norm_mul,mul_assoc,mul_add]
  exact mul_le_mul (hC t ht) hsum (norm_nonneg _) hp

/-- The two sides give equal contributions to the leading logarithm.
The error allows separate losses for horizontal and radial approach. -/
theorem transform_end (pt : IsUpperFixed L)
    (hg : ContinuousOn (fun t => g (u L t)) (Icc (-L.im) L.im)) :
    EndBound L (transform L g) (I * g L / Real.pi) := by
  intro ε hε
  obtain ⟨δ,hδ,M,hM,h₁⟩ := density_profile pt hg hε
  obtain ⟨P,hP,h₂⟩ := density_bound pt hg
  let c := I * g L / Real.pi
  let k := Real.log (2 * L.im) + Real.log δ
  let A := ε*k + M*(2*L.im) + ‖k • c‖
  let C := max A (P/δ)
  refine ⟨C,?_⟩
  have hdist : ∀ᶠ z : ℂ in 𝓝 L, ‖z-L‖ < 2 * L.im * δ := by
    have hp := mul_pos (mul_pos (by norm_num : (0:ℝ)<2) pt.pos) hδ
    filter_upwards [Metric.ball_mem_nhds L hp] with z hz
    simpa only [Metric.mem_ball,dist_eq_norm] using hz
  apply eventually_nhdsWithin_iff.mpr
  filter_upwards [hdist] with z hz' hz
  have hne : z ≠ L := by rintro rfl; exact lt_irrefl _ hz.1
  let r := ‖z-L‖
  have hr : 0 < r := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hd : r/δ ≤ 2*L.im := (div_le_iff₀ hδ).mpr hz'.le
  let U := (z.re-L.re)⁻¹ + (‖L‖-‖z‖)⁻¹
  have hU : 0 ≤ U := add_nonneg (inv_nonneg.mpr (sub_nonneg.mpr hz.1.le))
    (inv_nonneg.mpr (sub_nonneg.mpr hz.2.le))
  have htransform : transform L g z = ∫ t in -L.im..L.im, density L g z t := by
    unfold transform avg density
    rw [intervalIntegral.integral_const_mul]
  have hbound := integral_cutoff hr hδ hd hM (density_cont pt hg hz) c (h₁ z hne) (h₂ z hz)
  change ‖(∫ t in -L.im..L.im, density L g z t) + Real.log r • c‖ ≤
    ε * (-Real.log r) + A + P*U*(r/δ) at hbound
  rw [←htransform,real_smul] at hbound
  apply hbound.trans
  have hu : r*U = r/(z.re-L.re)+r/(‖L‖-‖z‖) := by
    unfold U
    rw [mul_add,div_eq_mul_inv,div_eq_mul_inv]
  have hh : P*U*(r/δ) ≤ C * (r*U) := by
    rw [show P*U*(r/δ) = (P/δ)*(r*U) by ring]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_nonneg hr.le hU)
  rw [hu] at hh
  have hk : A ≤ C := le_max_left _ _
  change _ ≤ ε * (-Real.log r) + C * (1 + r/(z.re - L.re) + r/(‖L‖ - ‖z‖))
  linarith only [hk,hh]

end Short.Kneser.Seam
