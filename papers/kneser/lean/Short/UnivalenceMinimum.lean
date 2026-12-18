import Short.UnivalenceSetup

/-! The imaginary part cannot attain a minimum in the upper half of the
region, even at either seam. Compactness away from the vertex then
gives strict positivity there. -/
noncomputable section
namespace Short.Kneser
open Set Filter Function Metric
open scoped Topology
variable {L : ℂ} {F : ℂ → ℂ}

private theorem lower_tile (H : EndMap L F) {z : ℂ} (hz : z ∈ tile L.re) (hi : 0 < z.im) :
    ∃ w ∈ initialRegion L, 0 < w.im ∧ (F w).im < (F z).im := by
  let U := {w : ℂ | 0 < w.im ∧ ‖w‖ < Real.exp L.re ∧
      (w.re ≤ L.re → Complex.exp w ∈ initialRegion L ∧ F (Complex.exp w) = F w + 1)}
  have hU : U ∈ 𝓝 z :=
    (continuousAt_const.eventually_lt Complex.continuous_im.continuousAt hi).and (H.near hz)
  have ht : F '' U ∈ 𝓝 (F z) := H.open_at (H.pt.tile_subset hz) (image_mem_map hU)
  let u := fun t : ℝ => F z - (t : ℂ) * Complex.I
  have hc : Continuous u := continuous_const.sub (Complex.continuous_ofReal.mul continuous_const)
  have hu : Tendsto u (𝓝[>] 0) (𝓝 (F z)) := by
    simpa [u] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨t,⟨w,hw,he⟩,ht'⟩ := ((hu.eventually ht).and eventually_mem_nhdsWithin).exists
  have hv : (F w).im < (F z).im := by
    rw [he]
    simpa [u] using (show 0 < t from ht')
  rcases le_total L.re w.re with hr|hr
  · exact ⟨w,H.pt.tile_subset ⟨hr,hw.2.1⟩,hw.1,hv⟩
  have hp : w.im < Real.pi := ((le_abs_self w.im).trans
    (Complex.abs_im_le_norm _)).trans_lt (hw.2.1.trans H.pt.re.exp_lt_pi)
  obtain ⟨ha,he⟩ := hw.2.2 hr
  refine ⟨Complex.exp w,ha,?_,by simpa [he] using hv⟩
  rw [Complex.exp_im]
  exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi hw.1 hp)

private theorem lower_region (H : EndMap L F) {z : ℂ} (hz : z ∈ initialRegion L)
    (hi : 0 < z.im) : ∃ w ∈ initialRegion L, 0 < w.im ∧ (F w).im < (F z).im := by
  rcases H.pt.split_region hz with h | ⟨ht,he⟩
  · exact lower_tile H h hi
  have hh := (H.seam _ ht he).self_of_nhds
  have hx := Complex.exp_log (H.pt.ne_zero_mem hz)
  rw [hx] at hh
  have hlog : 0 < (Complex.log z).im := by
    by_contra! hn
    have hs := Real.sin_nonpos_of_nonpos_of_neg_pi_le hn (Complex.neg_pi_lt_log_im z).le
    have hu := mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos (Complex.log z).re).le hs
    rw [← Complex.exp_im,hx] at hu
    exact hi.not_ge hu
  simpa [hh] using lower_tile H ht hlog

theorem IsUpperFixed.segment_of_region (pt : IsUpperFixed L) {z : ℂ}
    (hz : z ∈ initialRegion L) : z.re ∈ Icc L.re (Real.exp L.re) :=
  ⟨hz.1,(le_abs_self _).trans ((Complex.abs_re_le_norm _).trans (hz.2.1.trans_eq pt.radius))⟩

theorem EndMap.positive (H : EndMap L F) {z : ℂ} (hz : z ∈ initialRegion L) (hi : 0 < z.im) :
    0 < (F z).im := by
  by_contra! hn
  obtain ⟨w,hw,hwi,hw'⟩ := lower_region H hz hi
  have hwneg := hw'.trans_le hn
  have hc := H.top.eventually (eventually_gt_atTop (0 : ℝ))
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhdsWithin_iff.mp hc
  let S := closedBall (0 : ℂ) ‖L‖ ∩
    {z : ℂ | L.re ≤ z.re ∧ 0 ≤ z.im ∧ r ≤ dist z L}
  have hS : IsCompact S := (isCompact_closedBall _ _).inter_right
    ((isClosed_le continuous_const Complex.continuous_re).inter
      ((isClosed_le continuous_const Complex.continuous_im).inter
      (isClosed_le continuous_const (continuous_id.dist continuous_const))))
  have hm {v : ℂ} (hv : v ∈ initialRegion L) (hiv : 0 < v.im) (hnv : (F v).im < 0) : v ∈ S := by
    refine ⟨mem_closedBall_zero_iff.mpr hv.2.1,hv.1,hiv.le,?_⟩
    by_contra! hv'
    exact hnv.asymm (hball ⟨hv',hv⟩)
  have hout : S ⊆ initialRegion L := by
    intro v hv
    refine ⟨hv.2.1,mem_closedBall_zero_iff.mp hv.1,?_,?_⟩
    · intro e
      have hh := hv.2.2.2
      rw [e,dist_self] at hh
      exact hr.not_ge hh
    · intro e
      have hh := hv.2.2.1
      rw [e] at hh
      change 0 ≤ -L.im at hh
      linarith [H.pt.pos]
  have hcont : ContinuousOn (fun v => (F v).im) S :=
    Complex.continuous_im.comp_continuousOn (H.analytic.continuousOn.mono hout)
  have hwS := hm hw hwi hwneg
  obtain ⟨b,hb,hmin⟩ := hS.exists_isMinOn ⟨w,hwS⟩ hcont
  have hbneg : (F b).im < 0 := (hmin hwS).trans_lt hwneg
  have hbpos : 0 < b.im := by
    rcases eq_or_lt_of_le hb.2.2.1 with hh|hp
    · have hbr : (b.re : ℂ) = b := Complex.ext rfl hh
      have he := H.real b.re (H.pt.segment_of_region (hout hb))
      rw [hbr] at he
      exact (hbneg.ne he).elim
    · exact hp
  obtain ⟨u,hu,hui,hult⟩ := lower_region H (hout hb) hbpos
  exact hult.not_ge (hmin (hm hu hui (hult.trans hbneg)))

theorem EndMap.real_input (H : EndMap L F) {z : ℂ} (hz : z ∈ initialRegion L)
    (hi : (F z).im = 0) : (z.re : ℂ) = z := by
  refine Complex.ext rfl ?_
  rcases lt_trichotomy z.im 0 with hn|he|hp
  · have hv := H.positive (star_mem_initialRegion hz) (show 0 < -z.im by linarith)
    rw [H.reflect _ hz] at hv
    change 0 < -(F z).im at hv
    linarith
  · exact he.symm
  · exact ((H.positive hz hp).ne' hi).elim

end Short.Kneser
