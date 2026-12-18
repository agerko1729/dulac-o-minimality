import Short.UnivalenceDisk
import Short.TilingLocal

/-! Dividing by the logarithmic scale gives the same limit in every angle
of approach inside the initial region. -/
noncomputable section
namespace Short.Kneser.Seam
open Set Filter Function Complex Metric
open scoped Topology
variable {α : Type*} {l : Filter α} {r : α → ℝ} {v : α → ℂ}
  {w L c : ℂ} {F : ℂ → ℂ}

private theorem germ (pt : IsUpperFixed L) (hf : AnalyticOnNhd ℂ F (initialRegion L))
    (he : ∀ z : ℂ, z.re = L.re → ‖z‖ < ‖L‖ → F (exp z) = F z + 1)
    (z : ℂ) (ht : z ∈ tile L.re) (hr : z.re = L.re) :
    ∀ᶠ w in 𝓝 z, F (Complex.exp w) = F w + 1 := by
  have hx : AnalyticAt ℂ (F ∘ Complex.exp) z :=
    (hf _ (pt.exp_seam ht hr)).comp analyticAt_cexp
  have hy : AnalyticAt ℂ (fun w => F w + 1) z :=
    (hf _ (pt.tile_subset ht)).add analyticAt_const
  have hh : z ∈ closure ({w | F (Complex.exp w) = F w + 1} \ {z}) := by
    let u := fun t : ℝ => z + (t : ℂ) * Complex.I
    have hc : Continuous u := continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    have hu : Tendsto u (𝓝[>] 0) (𝓝 z) := by
      simpa [u] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    apply mem_closure_of_tendsto hu
    have hb : ∀ᶠ w in 𝓝 z, ‖w‖ < ‖L‖ :=
      continuous_norm.continuousAt.eventually_lt continuousAt_const (ht.2.trans_eq pt.radius.symm)
    filter_upwards [hu.eventually hb,eventually_mem_nhdsWithin] with t ht hp
    exact ⟨he _ (by simp [u,hr]) ht,by simp [u,(show 0 < t from hp).ne']⟩
  exact (hx.frequently_eq_iff_eventually_eq hy).mp
    (mem_closure_ne_iff_frequently_within.mp hh)

private theorem log_back (pt : IsUpperFixed L)
    (he : ∀ z ∈ tile L.re, z.re = L.re → ∀ᶠ u in 𝓝 z, F (exp u) = F u + 1)
    {z : ℂ} (hz : z ∈ initialRegion L) :
    endExtension L F (log z) = F z - 1 := by
  have hp := pt.re.pos.trans_le hz.1
  rcases lt_or_eq_of_le hz.2.1 with hlt | heq
  · rw [endExtension,ite_eq_left ((pt.log_re_lt_end hp).mpr hlt),exp_log (end_nonzero hp)]
  obtain ⟨hm,hr⟩ := pt.log_edge hz heq
  have hs := (he _ hm hr).self_of_nhds
  rw [exp_log (end_nonzero hp)] at hs
  rw [endExtension_eq hm.1 (hm.2.le.trans_eq pt.radius.symm),hs,add_sub_cancel_right]

theorem EndBound.ray_limit (hb : EndBound L F c) (pt : IsUpperFixed L)
    (hf : AnalyticOnNhd ℂ F (initialRegion L))
    (he : ∀ z ∈ tile L.re, z.re = L.re → ∀ᶠ w in 𝓝 z, F (exp w) = F w + 1)
    (hr : Tendsto r l (𝓝[>] 0)) (hv : Tendsto v l (𝓝 w)) (hw : w ∈ endRays L)
    (hz : ∀ᶠ n in l, center L (r n) (v n) ∈ initialRegion L) :
    Tendsto (fun n => qlog (r n) • F (center L (r n) (v n))) l (𝓝 c) := by
  have h : Tendsto (fun n => rescaled L F c (r n) (v n)) l (𝓝 0) := by
    by_cases hw0 : w.re = 0
    · exact hb.on_left pt hf he hr hv hw hw0
    rcases lt_or_eq_of_le hw.2.2 with hd | hd
    · exact hb.off_left pt hr hv hd (pt.ray_signs hw).1 hw0
    have h0 : (w/L).re = 0 := by rw [div_re,← add_div,hd,zero_div]
    have h1 : (w/L).im < 0 := by
      rw [div_im,← sub_div]
      exact div_neg_of_neg_of_pos (sub_neg.mpr
        ((mul_neg_of_neg_of_pos hw.2.1 pt.re.pos).trans_le (mul_nonneg hw.1 pt.pos.le)))
        (normSq_pos.mpr (end_nonzero pt.re.pos))
    have hw' : w/L ∈ endRays L := by
      refine ⟨h0.ge,h1,?_⟩
      rw [h0,zero_mul,zero_add]
      exact (mul_neg_of_neg_of_pos h1 pt.pos).le
    have hv' := changeDir_lim (end_log_diff pt.re.pos) hr hv
    rw [← div_eq_mul_inv] at hv'
    have hk := (hb.on_left pt hf he hr hv' hw' h0).add ((qlog_zero.comp hr).smul_const (1:ℂ))
    rw [zero_smul,add_zero] at hk
    apply hk.congr'
    filter_upwards [hz] with n hn
    dsimp only [comp_apply,rescaled]
    rw [changeDir_eq pt.log_fixed_end,log_back pt he hn,endExtension_eq hn.1 hn.2.1,smul_sub]
    abel
  have h' := h.add_const c
  rw [zero_add] at h'
  apply h'.congr'
  filter_upwards [hz] with n hn
  rw [rescaled,sub_add_cancel,endExtension_eq hn.1 hn.2.1]

theorem EndBound.global_limit (hb : EndBound L F c) (pt : IsUpperFixed L)
    (hf : AnalyticOnNhd ℂ F (initialRegion L))
    (he : ∀ z : ℂ, z.re = L.re → ‖z‖ < ‖L‖ → F (exp z) = F z + 1) :
    Tendsto (fun z => qlog ‖z-L‖ • F z) (𝓝[initialRegion L] L) (𝓝 c) := by
  apply tendsto_of_subseq_tendsto
  intro x hx'
  have hx := hx'.eventually eventually_mem_nhdsWithin
  let r := fun n => ‖x n-L‖
  let v := fun n => (r n)⁻¹ • (x n-L)
  have hr : ∀ᶠ n in atTop, 0 < r n :=
    hx.mono (fun _ hn => norm_pos_iff.mpr (sub_ne_zero.mpr hn.2.2.1))
  have hv : ∀ᶠ n in atTop, v n ∈ endRays L := by
    filter_upwards [hx,hr] with n hn hp
    exact endRays_smul (pt.rays_of_initial hn) (inv_pos.mpr hp)
  have hvs : ∀ᶠ n in atTop, v n ∈ Metric.sphere 0 1 := by
    filter_upwards [hr] with n hn
    rw [Metric.mem_sphere,dist_zero_right]
    dsimp only [v]
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hn)]
    exact inv_mul_cancel₀ hn.ne'
  have hr' : Tendsto r atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,hr⟩
    simpa only [sub_self,norm_zero] using ((hx'.mono_right nhdsWithin_le_nhds).sub_const L).norm
  have heq : ∀ᶠ n in atTop, center L (r n) (v n) = x n := by
    filter_upwards [hr] with n hn
    rw [center,show v n = (r n)⁻¹ • (x n-L) from rfl,smul_smul,mul_inv_cancel₀ hn.ne',
      one_smul,add_sub_cancel]
  obtain ⟨u,hu,k,hk,hlim⟩ := (isCompact_sphere (0 : ℂ) 1).tendsto_subseq' hvs.frequently
  have hu' : u ∈ endRays L := by
    apply pt.ray_of_re (by rintro rfl; simp at hu)
    · exact ge_of_tendsto (continuous_re.continuousAt.tendsto.comp hlim)
        ((hk.tendsto_atTop.eventually hv).mono fun n hn => hn.1)
    · have hc : Continuous (fun z : ℂ => z.re * L.re + z.im * L.im) := by fun_prop
      exact le_of_tendsto (hc.continuousAt.tendsto.comp hlim)
        ((hk.tendsto_atTop.eventually hv).mono fun n hn => hn.2.2)
  refine ⟨k,?_⟩
  have h := hb.ray_limit pt hf (germ pt hf he) (hr'.comp hk.tendsto_atTop) hlim hu'
    (hk.tendsto_atTop.eventually ((heq.and hx).mono (fun n hn => hn.1.symm ▸ hn.2)))
  refine h.congr' ?_
  filter_upwards [hk.tendsto_atTop.eventually heq] with n hn
  dsimp only [comp_apply]
  rw [hn]

theorem upper_diverges (pt : IsUpperFixed L) (hf : AnalyticOnNhd ℂ F (initialRegion L))
    (he : ∀ z : ℂ, z.re = L.re → ‖z‖ < ‖L‖ → F (Complex.exp z) = F z + 1)
    (hp : 0 < c.im) (hb : EndBound L F c) :
    Tendsto (fun z => (F z).im) (𝓝[initialRegion L] L) atTop := by
  have h := (continuous_im.tendsto _).comp (hb.global_limit pt hf he)
  have hd : Tendsto (fun z : ℂ => ‖z-L‖) (𝓝[initialRegion L] L) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have hc : Continuous (fun z : ℂ => ‖z-L‖) := by fun_prop
      simpa using (hc.tendsto L).mono_left nhdsWithin_le_nhds
    · filter_upwards [eventually_mem_nhdsWithin] with z hz
      exact norm_pos_iff.mpr (sub_ne_zero.mpr hz.2.2.1)
  apply Filter.tendsto_atTop.mpr
  intro b
  have hq := (qlog_zero.comp hd).mul_const b
  rw [zero_mul] at hq
  filter_upwards [hd.eventually qlog_positive,hq.eventually_lt h hp] with z hpos hlt
  simp only [comp_apply,smul_im,smul_eq_mul] at hlt
  exact (lt_of_mul_lt_mul_left hlt hpos.le).le

end Short.Kneser.Seam
