import Short.TilingGeometry

/-! Extension of the Abel map across both edges of the initial region. -/

noncomputable section
namespace Short.Kneser
open Set Filter Complex
open scoped Topology

variable {L : ℂ} {F : ℂ → ℂ}

def endExtension (L : ℂ) (F : ℂ → ℂ) (z : ℂ) : ℂ :=
  if z.re < L.re then F (exp z) - 1 else if ‖L‖ < ‖z‖ then F (log z) + 1 else F z

theorem endExtension_eq {z : ℂ} (hr : L.re ≤ z.re) (hn : ‖z‖ ≤ ‖L‖) :
    endExtension L F z = F z := by
  simp only [endExtension,ite_eq_right hr.not_gt,ite_eq_right hn.not_gt]

private theorem collar_initial {z : ℂ} (hz : z ∈ endCollar L)
    (hr : L.re ≤ z.re) (hn : ‖z‖ ≤ ‖L‖) : z ∈ initialRegion L := by
  refine ⟨hr,hn,?_,?_⟩
  · intro he
    simpa [he] using hz.2.2.2
  · intro he
    simpa [he] using hz.2.2.2

private theorem collar_exp (h : IsUpperFixed L) {z : ℂ} (hz : z ∈ endCollar L)
    (hr : z.re < L.re) : exp z ∈ initialRegion L := by
  apply h.subset_initialRegion (Or.inr ?_)
  refine ⟨hz.2.1.le,?_⟩
  simpa only [norm_exp] using Real.exp_lt_exp.mpr hr

private theorem collar_log (h : IsUpperFixed L) {z : ℂ} (hz : z ∈ endCollar L)
    (hn : ‖L‖ ≤ ‖z‖) : log z ∈ tile L.re := by
  exact ⟨le_of_not_gt (fun hc => hn.not_gt ((h.log_re_lt_end hz.1).mp hc)),
    h.radius ▸ hz.2.2.1⟩

theorem endExtension_diff (h : IsUpperFixed L) (hf : AnalyticOnNhd ℂ F (initialRegion L))
    (he : ∀ z ∈ tile L.re, z.re = L.re → ∀ᶠ w in 𝓝 z, F (exp w) = F w + 1)
    {z : ℂ} (hz : z ∈ endCollar L) : DifferentiableAt ℂ (endExtension L F) z := by
  rcases lt_trichotomy z.re L.re with hr | hr | hr
  · have hd := (hf _ (collar_exp h hz hr)).differentiableAt.comp z (hasDerivAt_exp z).differentiableAt
    apply (hd.sub_const 1).congr_of_eventuallyEq
    filter_upwards [continuous_re.continuousAt.eventually_lt continuousAt_const hr] with w hw
    simp only [endExtension,ite_eq_left hw,Function.comp_apply]
  · have hn : ‖z‖ < ‖L‖ := hz.2.2.2.resolve_left (not_lt_of_ge hr.le)
    have ht : z ∈ tile L.re := ⟨hr.ge,h.radius ▸ hn⟩
    apply (hf z (h.subset_initialRegion (Or.inr ht))).differentiableAt.congr_of_eventuallyEq
    filter_upwards [continuous_norm.continuousAt.eventually_lt continuousAt_const hn,
      he _ ht hr] with w hw hew
    simp only [endExtension,ite_eq_right hw.le.not_gt,hew,add_sub_cancel_right,ite_self]
  · have hp : ∀ᶠ w in 𝓝 z, L.re < w.re :=
      continuousAt_const.eventually_lt continuous_re.continuousAt hr
    rcases lt_trichotomy ‖z‖ ‖L‖ with hn | hn | hn
    · apply (hf z (collar_initial hz hr.le hn.le)).differentiableAt.congr_of_eventuallyEq
      filter_upwards [hp,continuous_norm.continuousAt.eventually_lt continuousAt_const hn] with w hw hw'
      exact endExtension_eq hw.le hw'.le
    · have ht := collar_log h hz hn.ge
      have hl : (log z).re = L.re := by rw [log_re,hn,h.radius,Real.log_exp]
      have hnear := (end_log_diff hz.1).continuousAt.tendsto.eventually (he _ ht hl)
      apply (hf z (collar_initial hz hr.le hn.le)).differentiableAt.congr_of_eventuallyEq
      filter_upwards [hp,hnear] with w hw hw'
      rw [exp_log (end_nonzero (h.re.pos.trans hw))] at hw'
      simp only [endExtension,ite_eq_right hw.le.not_gt,←hw',ite_self]
    · have ht := collar_log h hz hn.le
      have hd := (hf _ (h.subset_initialRegion (Or.inr ht))).differentiableAt.comp z
        (end_log_diff hz.1).differentiableAt
      apply (hd.add_const 1).congr_of_eventuallyEq
      filter_upwards [hp,continuousAt_const.eventually_lt continuous_norm.continuousAt hn] with w hw hw'
      simp only [endExtension,ite_eq_right hw.le.not_gt,ite_eq_left hw',Function.comp_apply]

theorem endExtension_lower (h : IsUpperFixed L) {c : ℝ}
    (hc : ∀ᶠ z in 𝓝[initialRegion L] L, c ≤ (F z).im) :
    ∀ᶠ z in 𝓝 L, z ∈ endCollar L → c ≤ (endExtension L F z).im := by
  have hb := eventually_nhdsWithin_iff.mp hc
  have he : Tendsto exp (𝓝 L) (𝓝 L) := by simpa only [h.fixed] using (hasDerivAt_exp L).continuousAt.tendsto
  have hl : Tendsto log (𝓝 L) (𝓝 L) := by simpa only [h.log_fixed_end] using (end_log_diff h.re.pos).continuousAt.tendsto
  filter_upwards [hb,he.eventually hb,hl.eventually hb] with z h₀ h₁ h₂ hz
  unfold endExtension
  split_ifs with hr hn
  · simpa using h₁ (collar_exp h hz hr)
  · simpa using h₂ (h.subset_initialRegion (Or.inr (collar_log h hz hn.le)))
  · exact h₀ (collar_initial hz (le_of_not_gt hr) (le_of_not_gt hn))

/-- On a fixed ball of directions the rescalings are eventually
holomorphic and preserve any eventual lower bound for the imaginary part. -/
theorem endExtension_scaled (h : IsUpperFixed L) (hf : AnalyticOnNhd ℂ F (initialRegion L))
    (he : ∀ z ∈ tile L.re, z.re = L.re → ∀ᶠ w in 𝓝 z, F (exp w) = F w + 1)
    (r : ℕ → ℝ) (hr : ∀ n, 0 < r n) (ht : Tendsto r atTop (𝓝 0))
    {w : ℂ} (hw : w ∈ endRays L) :
    ∃ R > 0, ∀ c : ℝ, (∀ᶠ z in 𝓝[initialRegion L] L, c ≤ (F z).im) →
      ∀ᶠ n in atTop,
        DifferentiableOn ℂ (fun v => endExtension L F (L + r n • v)) (Metric.ball w R) ∧
        ∀ v ∈ Metric.ball w R, c ≤ (endExtension L F (L + r n • v)).im := by
  obtain ⟨U,hU,V,hV,huv⟩ := mem_nhds_prod_iff.mp (h.collar_near_ray hw)
  obtain ⟨R,hR,hRV⟩ := Metric.mem_nhds_iff.mp hV
  refine ⟨R,hR,fun c hc => ?_⟩
  have he' := endExtension_lower h hc
  obtain ⟨δ,hδ,hδ'⟩ := Metric.mem_nhds_iff.mp (inter_mem hU he')
  have hlim : Tendsto (fun n => r n * (R + ‖w‖)) atTop (𝓝 0) := by
    simpa only [zero_mul] using ht.mul_const (R + ‖w‖)
  filter_upwards [hlim.eventually (Iio_mem_nhds hδ)] with n hn
  have hall (v : ℂ) (hv : v ∈ Metric.ball w R) :
      L + r n • v ∈ endCollar L ∧ c ≤ (endExtension L F (L + r n • v)).im := by
    have hb : ‖v‖ < R + ‖w‖ := by
      rw [Metric.mem_ball,dist_eq_norm] at hv
      linarith [norm_sub_norm_le v w]
    have hv' : L + r n • v ∈ Metric.ball L δ := by
      rw [Metric.mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos (hr n)]
      exact (mul_lt_mul_of_pos_left hb (hr n)).trans hn
    obtain ⟨hu,he''⟩ := hδ' hv'
    have hc' : L + r n • v ∈ endCollar L :=
      huv (show (L + r n • v,v) ∈ U ×ˢ V from ⟨hu,hRV hv⟩) (r n) (hr n) rfl
    exact ⟨hc', he'' hc'⟩
  refine ⟨?_,fun v hv => (hall v hv).2⟩
  intro v hv
  have hd : DifferentiableAt ℂ (fun s : ℂ => L + r n • s) v := by
    simp only [Complex.real_smul]
    fun_prop
  exact ((endExtension_diff h hf he (hall v hv).1).comp v hd).differentiableWithinAt

end Short.Kneser
