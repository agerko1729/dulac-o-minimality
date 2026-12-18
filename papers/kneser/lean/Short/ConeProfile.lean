import Short.SeamGeometry
import Short.ConeKernel

/-! Rescaled boundary kernels and uniform estimates on the chord. -/
noncomputable section
namespace Short.Kneser.Seam
open Set Filter MeasureTheory Complex
open scoped Topology Interval
variable {L : ℂ} {g : ℂ → ℂ}

private theorem bound_on_chord {a b : ℝ} (hab : a ≤ b) (v : ℝ → ℂ)
    (hv : ContinuousOn v (Icc a b)) {ε : ℝ} (he : 0 < ε) :
    ∃ M ≥ (0:ℝ), ∀ t ∈ Icc a b, ‖v t-v b‖ < ε + M*(b-t) := by
  obtain ⟨δ,hδ,hv'⟩ := Metric.continuousWithinAt_iff.mp (hv b ⟨hab,le_rfl⟩) ε he
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hv.sub (show ContinuousOn (fun _ : ℝ => v b) (Icc a b) from continuousOn_const))
  have hC' : 0 ≤ C := (norm_nonneg _).trans (hC b ⟨hab,le_rfl⟩)
  let M := C/δ
  have hM : 0 ≤ M := div_nonneg hC' hδ.le
  refine ⟨M,hM,fun t ht => ?_⟩
  rcases lt_or_ge (b-t) δ with h | h
  · have hd : dist t b < δ := by rwa [dist_comm,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr ht.2)]
    have hh := hv' ht hd
    rw [dist_eq_norm] at hh
    exact hh.trans_le (le_add_of_nonneg_right (mul_nonneg hM (sub_nonneg.mpr ht.2)))
  · have hm' := mul_le_mul_of_nonneg_left h hM
    rw [show M*δ = C from div_mul_cancel₀ C hδ.ne'] at hm'
    exact ((hC t ht).trans hm').trans_lt (lt_add_of_pos_left _ he)

private theorem profile_bound {a b : ℝ} (hab : a ≤ b) (v : ℂ × ℝ → ℂ)
    (hv : ∀ t ∈ Icc a b, ContinuousWithinAt v {p | p.2 ∈ Icc a b} (0,t))
    {ε : ℝ} (he : 0 < ε) :
    ∃ δ > 0, ∃ M ≥ (0:ℝ), ∀ w : ℂ, ‖w‖ ≤ δ → ∀ t ∈ Icc a b,
      ‖v (w,t)-v (0,b)‖ ≤ ε + M*(b-t) := by
  have hc : ContinuousOn (fun t : ℝ => v (0,t)) (Icc a b) := by
    intro t ht
    exact (hv t ht).comp (continuousWithinAt_const.prodMk continuousWithinAt_id) (fun _ h => h)
  obtain ⟨M,hM,hM'⟩ := bound_on_chord hab _ hc he
  have ha : ∀ᶠ w : ℂ in 𝓝 0, ∀ t ∈ Icc a b, t ∈ Icc a b →
      ‖v (w,t)-v (0,b)‖ < ε + M*(b-t) := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t ht
    have hf : ContinuousWithinAt (fun p => ‖v p-v (0,b)‖)
        {p : ℂ × ℝ | p.2 ∈ Icc a b} (0,t) := ((hv t ht).sub continuousWithinAt_const).norm
    have hg : Continuous (fun p : ℂ × ℝ => ε + M*(b-p.2)) := by fun_prop
    have hh := (hf.tendsto.sub (hg.continuousAt.continuousWithinAt).tendsto).eventually
      (Iio_mem_nhds (sub_neg.mpr (hM' t ht)))
    filter_upwards [eventually_nhdsWithin_iff.mp hh] with p hp hp'
    exact sub_neg.mp (hp hp')
  obtain ⟨δ,hδ,hv'⟩ := Metric.mem_nhds_iff.mp ha
  refine ⟨δ/2,half_pos hδ,M,hM,fun w hw t ht => ?_⟩
  exact (hv' (Metric.mem_ball.mpr (by rw [dist_zero_right]; linarith)) t ht ht).le

/-- The unscaled integrand, including the averaging factor. -/
def density (L : ℂ) (g : ℂ → ℂ) (z : ℂ) (t : ℝ) : ℂ :=
  (↑(2*Real.pi) : ℂ)⁻¹ * (g (u L t) * ((u L t-z)⁻¹ + exp (u L t)/(exp (u L t)-z)))

private def tangent (L : ℂ) (t : ℝ) : ℂ := -I * L * Seed.S (u L t-L)

private def profile (L : ℂ) (g : ℂ → ℂ) (p : ℂ × ℝ) : ℂ :=
  (↑(2*Real.pi) : ℂ)⁻¹ * (g (u L p.2) * ((-I-p.1)⁻¹ + exp (u L p.2)/(tangent L p.2-p.1)))

private theorem profile_cont (pt : IsUpperFixed L)
    (hg : ContinuousOn (fun t => g (u L t)) (Icc (-L.im) L.im))
    (t : ℝ) (ht : t ∈ Icc (-L.im) L.im) :
    ContinuousWithinAt (profile L g) {p | p.2 ∈ Icc (-L.im) L.im} (0,t) := by
  have hs : Seed.S (u L t-L) ≠ 0 := S_nonzero (by
    simpa only [u_right] using diff_height pt ht ⟨edge_le pt,le_rfl⟩)
  have ht' : tangent L t ≠ 0 := mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr I_ne_zero)
    (norm_pos_iff.mp (by linarith [(radius_bounds pt).1]))) hs
  have hu : Continuous (fun p : ℂ × ℝ => u L p.2) := (u_cont L).comp continuous_snd
  have htan : Continuous (fun p : ℂ × ℝ => tangent L p.2) :=
    continuous_const.mul (Seed.diff_S.continuous.comp (hu.sub continuous_const))
  have hgg : ContinuousWithinAt (fun p : ℂ × ℝ => g (u L p.2))
      {p | p.2 ∈ Icc (-L.im) L.im} (0,t) :=
    (hg t ht).comp (f := Prod.snd) (x := ((0:ℂ),t))
      continuous_snd.continuousAt.continuousWithinAt (fun _ h => h)
  unfold profile
  apply continuousWithinAt_const.mul
  apply hgg.mul
  apply ContinuousWithinAt.add
  · apply ContinuousWithinAt.inv₀
    · exact (continuous_const.sub continuous_fst).continuousAt.continuousWithinAt
    · simp
  · apply ContinuousWithinAt.div
    · exact (continuous_exp.comp hu).continuousAt.continuousWithinAt
    · exact (htan.sub continuous_fst).continuousAt.continuousWithinAt
    · simpa only [sub_zero] using ht'

private theorem profile_end (pt : IsUpperFixed L) :
    profile L g (0,L.im) = I * g L / Real.pi := by
  have hl : L ≠ 0 := norm_pos_iff.mp (by linarith [(radius_bounds pt).1])
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  simp only [profile,tangent,u_right,sub_zero,sub_self,Seed.S_zero,mul_one,pt.fixed]
  push_cast
  field_simp
  rw [I_sq]
  ring

private theorem separation (pt : IsUpperFixed L) (t : ℝ) :
    u L t - L = (L.im-t) • (-I) ∧ exp (u L t)-L = (L.im-t) • tangent L t := by
  have hh : u L t - L = (L.im-t) • (-I) := by
    apply Complex.ext <;> simp
  refine ⟨hh,?_⟩
  have hs := Seed.S_eq (u L t - L)
  have he : exp (u L t - L) * L = exp (u L t) := by
    calc
      _ = exp (u L t-L)*exp L := by rw [pt.fixed]
      _ = _ := by rw [← exp_add, sub_add_cancel]
  have hsub : (u L t - L)*Seed.S (u L t - L)*L = exp (u L t)-L := by
    rw [hs,sub_mul,he,one_mul]
  rw [←hsub]
  nth_rw 1 [hh]
  simp only [tangent,Complex.real_smul]
  ring

private theorem profile_eq (pt : IsUpperFixed L) (z : ℂ) {t : ℝ} (ht : t < L.im) :
    (L.im-t) • density L g z t = profile L g ((L.im-t)⁻¹ • (z-L),t) := by
  let d := L.im-t
  let w := d⁻¹ • (z-L)
  have hd : d ≠ 0 := (sub_pos.mpr ht).ne'
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd
  have hw : d • w = z-L := by unfold w; rw [smul_smul,mul_inv_cancel₀ hd,one_smul]
  have he : u L t-z = d • (-I-w) := by
    rw [smul_sub,← (separation pt t).1,hw]
    abel
  have he' : exp (u L t)-z = d • (tangent L t-w) := by
    rw [smul_sub,← (separation pt t).2,hw]
    abel
  change d • density L g z t = profile L g (w,t)
  unfold density profile
  rw [he,he']
  simp only [Complex.real_smul,div_eq_mul_inv,mul_inv_rev]
  field_simp

theorem density_profile (pt : IsUpperFixed L)
    (hg : ContinuousOn (fun t => g (u L t)) (Icc (-L.im) L.im))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∃ M ≥ (0:ℝ), ∀ z : ℂ, z ≠ L → ∀ t ∈ Icc (-L.im) L.im,
      ‖z-L‖ ≤ δ*(L.im-t) →
      ‖(L.im-t) • density L g z t - I * g L / Real.pi‖ ≤ ε + M*(L.im-t) := by
  obtain ⟨δ,hδ,M,hM,hbound⟩ := profile_bound (edge_le pt) _ (profile_cont pt hg) hε
  refine ⟨δ,hδ,M,hM,fun z hz t ht hr => ?_⟩
  have hh : 0 < L.im-t := pos_of_mul_pos_right
    ((norm_pos_iff.mpr (sub_ne_zero.mpr hz)).trans_le hr) hδ.le
  rw [profile_eq pt z (sub_pos.mp hh),←profile_end pt]
  apply hbound _ _ t ht
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hh),inv_mul_eq_div]
  exact (div_le_iff₀ hh).mpr hr

end Short.Kneser.Seam
