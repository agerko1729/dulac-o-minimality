import Short.SeamBase
import AbelFormalization.AnalyticCircleParameter

noncomputable section
namespace Short.Kneser.Seam
open Complex Set Filter MeasureTheory
open scoped Topology Interval
set_option autoImplicit false

open AbelFormalization

theorem interval_an {a b : ℝ} {g : ℝ → ℂ} {Q : ℂ × ℂ → ℂ} {w L : ℂ}
    (hle : a ≤ b) (hg : ContinuousOn g (Icc a b))
    (hk : ∀ t ∈ Icc a b, AnalyticAt ℂ Q (w,u L t)) :
    AnalyticAt ℂ (fun z ↦ ∫ t in a..b, g t * Q (z,u L t)) w := by
  let Ψ : ℂ × ℝ → ℂ × ℂ := fun v ↦ (v.1, u L v.2)
  have hc : Continuous Ψ := continuous_fst.prodMk ((u_cont L).comp continuous_snd)
  have he : ∀ᶠ z in 𝓝 w, ∀ t ∈ Icc a b, AnalyticAt ℂ Q (z,u L t) :=
    isCompact_Icc.eventually_forall_of_forall_eventually
      (fun t ht ↦ hc.continuousAt.eventually ((hk t ht).eventually_analyticAt))
  obtain ⟨U,hU,ho,hw⟩ := mem_nhds_iff.mp he
  have hq : ∀ p ∈ U ×ˢ uIcc a b, AnalyticAt ℂ Q (Ψ p) :=
    fun p hp ↦ hU hp.1 p.2 (by simpa only [uIcc_of_le hle] using hp.2)
  let D : ℂ × ℂ → ℂ →L[ℂ] ℂ := fun p ↦ circleParameterDerivative Q p.1 p.2
  have hD : ContinuousOn (fun p : ℂ × ℝ ↦ D (Ψ p)) (U ×ˢ uIcc a b) := by
    intro p hp
    have hd : ContinuousAt D (Ψ p) :=
      (hq p hp).fderiv.continuousAt.clm_comp continuousAt_const
    exact (hd.comp hc.continuousAt).continuousWithinAt
  have hG : ContinuousOn (fun p : ℂ × ℝ ↦ g p.2) (U ×ˢ uIcc a b) :=
    hg.comp continuous_snd.continuousOn
      (fun _ hp ↦ by simpa only [uIcc_of_le hle] using hp.2)
  have hQ : ContinuousOn (fun p : ℂ × ℝ ↦ Q (Ψ p)) (U ×ˢ uIcc a b) :=
    fun p hp ↦ ((hq p hp).continuousAt.comp hc.continuousAt).continuousWithinAt
  refine DifferentiableOn.analyticOnNhd ?_ ho w hw
  intro z hz
  have hh := hasFDerivAt_intervalIntegral_of_continuousOn
    (F := fun p ↦ g p.2 • Q (Ψ p)) (D := fun p ↦ g p.2 • D (Ψ p)) ho
    (hG.smul hQ) (hG.smul hD) (fun q hq' t ht ↦
      ((hq (q,t) ⟨hq', ht⟩).differentiableAt.hasFDerivAt.comp q
        (hasFDerivAt_prodMk_left (𝕜 := ℂ) q (u L t))).const_smul (g t)) hz
  exact hh.differentiableAt.differentiableWithinAt

theorem avg_an {L : ℂ} (hL : IsUpperFixed L) {g : ℝ → ℂ} {Q : ℂ × ℂ → ℂ} {w : ℂ}
    (hg : ContinuousOn g (Icc (-L.im) L.im))
    (hk : ∀ t ∈ Icc (-L.im) L.im, AnalyticAt ℂ Q (w,u L t)) :
    AnalyticAt ℂ (fun z ↦ avg L (fun t ↦ g t * Q (z,u L t))) w :=
  analyticAt_const.mul (interval_an (by linarith [hL.pos]) hg hk)

end Short.Kneser.Seam
