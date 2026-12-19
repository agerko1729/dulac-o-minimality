import KneserOutside

/-!
# Continuing the upper branch to the real sides

At a negative real number the upper continuation of log has imaginary
part π. To reach such a number from a real side of the initial region
takes either one or two principal logarithms. We keep track of the
branch analytically across each of these steps.
-/

noncomputable section
open Set Complex Filter
open scoped Topology
namespace Short.Kneser.History
set_option autoImplicit false

variable {L z : ℂ}

private lemma neg_log (h : z.im < 0) : log (-z) = log z + Real.pi*I := by
  apply Complex.ext
  · simp [log_re]
  · simp [log_im,arg_neg_eq_arg_add_pi_of_im_neg h]

private lemma branch_step (pt : IsUpperFixed L) (hz : z ∈ upper) (hi : z.im < L.im) :
    chart L z = high L (log z) + L := by
  let u := log (z-L) + log (dslope log L z)
  have hd : (z-L).im < 0 := sub_neg.mpr hi
  have hn := slope_negative pt.pos hz
  have he : exp u = log z-L := by
    have h : dslope log L z ≠ 0 := fun e => by simp [e] at hn
    have h' : z-L ≠ 0 := fun e => by simp [e] at hd
    unfold u
    rw [exp_add,exp_log h',exp_log h]
    simpa only [smul_eq_mul,pt.log_fixed_end] using sub_smul_dslope log L z
  have h₁ : -(2*Real.pi) < u.im := by
    unfold u
    rw [add_im]
    linarith [neg_pi_lt_log_im (z-L),neg_pi_lt_log_im (dslope log L z)]
  have h₂ : u.im < 0 := by
    unfold u
    rw [add_im,log_im,log_im]
    exact add_neg (arg_neg_iff.mpr hd) (arg_neg_iff.mpr hn)
  have h : log (-(log z-L)) = u + Real.pi*I := by
    rw [show -(log z-L) = exp (u + Real.pi*I) by rw [exp_add,he,exp_pi_mul_I,mul_neg_one]]
    apply log_exp <;> simp only [add_im,mul_I_im,ofReal_re] <;> linarith
  rw [chart,high,h,correction_step pt hz,turn]
  unfold u
  ring

private lemma branch_step_low (pt : IsUpperFixed L) (hz : z ∈ upper) (hi : z.im < L.im)
    (hl : (log z).im < L.im) : chart L z = chart L (log z) + L := by
  rw [branch_step pt hz hi,high,neg_log (z := log z-L) (sub_neg.mpr hl),add_sub_cancel_right,chart]

private lemma row_shift (hz : z ∈ row L) (k : ℤ) : z + k*L ∈ row L := by
  obtain ⟨w,hw,j,rfl⟩ := hz
  exact ⟨w,hw,j+k,by push_cast; ring⟩

private def ReachesRow (L : ℂ) (x : ℝ) :=
  ∃ f : ℂ → ℂ, AnalyticAt ℂ f x ∧ f x ∈ row L ∧ chart L =ᶠ[𝓝[upper] (x:ℂ)] f

variable (pt : IsUpperFixed L) {x : ℝ}
include pt

private lemma low_eventually : ∀ᶠ z : ℂ in 𝓝 (x:ℂ), z.im < L.im :=
  continuous_im.continuousAt.eventually_lt continuousAt_const pt.pos

private lemma negative_row (hx : x < 0) : ReachesRow L x := by
  let u (z : ℂ) := log (-z) + Real.pi*I
  have hu : AnalyticAt ℂ u x := by
    have hh : -(x:ℂ) ∈ slitPlane := mem_slitPlane_iff.mpr (.inl (neg_pos.mpr hx))
    exact (analyticAt_id.neg.clog hh).add analyticAt_const
  have hi : (u x).im = Real.pi := by
    simp only [u,← ofReal_neg,← ofReal_log (neg_pos.mpr hx).le,add_im,ofReal_im,mul_I_im,ofReal_re,zero_add]
  have hlog (z : ℂ) (hz : z ∈ upper) : log z = u z := by
    simpa only [u,neg_neg] using neg_log (z := -z) (neg_neg_of_pos (show 0 < z.im from hz))
  refine ⟨fun z => high L (u z) + L,
    ((high_analytic pt (hi.symm ▸ pt.lt_pi)).comp hu).add analyticAt_const,
    ⟨u x,hi,1,by simp⟩,?_⟩
  filter_upwards [eventually_mem_nhdsWithin,(low_eventually pt).filter_mono nhdsWithin_le_nhds]
    with z hz hl
  rw [branch_step pt hz hl,hlog z hz]

private lemma positive_row (hx : 0 < x) (h : ReachesRow L (Real.log x)) : ReachesRow L x := by
  obtain ⟨f,hf,hr,he⟩ := h
  have e := ofReal_log hx.le
  have hc : AnalyticAt ℂ log (x:ℂ) := analyticAt_clog (mem_slitPlane_iff.mpr (.inl hx))
  have ht : Tendsto log (𝓝[upper] (x:ℂ)) (𝓝[upper] (Real.log x : ℂ)) := by
    rw [e]
    exact tendsto_nhdsWithin_iff.mpr ⟨hc.continuousAt.continuousWithinAt,
      eventually_mem_nhdsWithin.mono (fun _ hw => log_upper hw)⟩
  refine ⟨fun z => f (log z) + L,((e ▸ hf).comp hc).add analyticAt_const,?_,?_⟩
  · simpa [← e] using row_shift hr 1
  filter_upwards [eventually_mem_nhdsWithin,(low_eventually pt).filter_mono nhdsWithin_le_nhds,
    ht.eventually ((low_eventually pt).filter_mono nhdsWithin_le_nhds),ht.eventually he] with z hz hl hl' hf'
  rw [branch_step_low pt hz hl hl',hf']

lemma extend_chart (hx : x ∈ Icc L.re (Real.exp L.re)) (hn : x ≠ 1) :
    ∃ f : ℂ → ℂ, AnalyticAt ℂ f x ∧ f x ∈ row L ∧ chart L =ᶠ[𝓝[upper] (x:ℂ)] f := by
  have hp := pt.re.pos.trans_le hx.1
  apply positive_row pt hp
  rcases hn.lt_or_gt with h | h
  · exact negative_row pt (Real.log_neg hp h)
  have hl := Real.log_pos h
  have hb : Real.log x < 1 := ((Real.log_le_iff_le_exp hp).mpr hx.2).trans_lt pt.re.lt_one
  exact positive_row pt hl (negative_row pt (Real.log_neg hl hb))

end Short.Kneser.History
