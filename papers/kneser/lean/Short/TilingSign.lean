import Short.TilingSymmetry
import Mathlib.Analysis.Calculus.DSlope

noncomputable section
open Set Function Filter Metric
open scoped Topology
namespace Short.Kneser
variable {L : ℂ} {F : ℂ → ℂ} {A : ℝ → ℝ}

theorem InitialMap.sample (H : InitialMap L F) (ha : IsUnivalentAbel A)
    (hr : ∀ x : ℝ, F x = A x) :
    ∃ z ∈ initialRegion L, 0 < z.im ∧ 0 < (F z).im := by
  let a : ℝ := L.re
  have hp : (a : ℂ) ∈ tile L.re := H.pt.mem_real_left
  have hd := (H.analytic _ (H.pt.tile_subset hp)).differentiableAt
  have de : deriv F (a : ℂ) = Complex.ofReal (deriv A a) := by
    have h := hd.hasDerivAt.comp_ofReal
    rw [show (fun x : ℝ => F x) = (fun x : ℝ => (A x : ℂ)) from funext hr] at h
    exact h.unique (ha.differentiable a).hasDerivAt.ofReal_comp
  have hs : ContinuousAt (fun z : ℂ => (dslope F a z).re) a :=
    Complex.continuous_re.continuousAt.comp (continuousAt_dslope_same.mpr hd)
  have hl : ∀ᶠ z in 𝓝 (a : ℂ), 0 < (dslope F a z).re :=
    continuousAt_const.eventually_lt hs (by simpa [dslope_same,de] using ha.deriv_pos a)
  have hn : ∀ᶠ z in 𝓝 (a : ℂ), ‖z‖ < Real.exp L.re :=
    continuous_norm.continuousAt.eventually_lt continuousAt_const hp.2
  let t := fun y : ℝ => (a : ℂ) + (y : ℂ) * Complex.I
  have hc : Continuous t := continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have ht : Tendsto t (𝓝[>] 0) (𝓝 (a : ℂ)) := by
    simpa [t] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨y,⟨hy,hny⟩,hpy⟩ := ((ht.eventually (hl.and hn)).and eventually_mem_nhdsWithin).exists
  change 0 < y at hpy
  have hm := congrArg Complex.im (sub_smul_dslope F (a : ℂ) (t y))
  have hh : (F (t y)).im = y * (dslope F a (t y)).re := by
    simpa [smul_eq_mul,Complex.mul_im,t,hr] using hm.symm
  refine ⟨t y,H.pt.tile_subset ⟨by simp [t,a],hny⟩, by simpa [t] using hpy, ?_⟩
  rw [hh]
  exact mul_pos hpy hy

theorem InitialMap.positive (H : InitialMap L F) (ha : IsUnivalentAbel A)
    (hr : ∀ x : ℝ, F x = A x) :
    ∀ z ∈ initialRegion L, 0 < z.im → 0 < (F z).im := by
  let U := initialRegion L ∩ Complex.im ⁻¹' Ioi 0
  have hu : IsPreconnected U :=
    (H.pt.convex.inter ((convex_Ioi _).linear_preimage Complex.imCLM.toLinearMap)).isPreconnected
  have hc : ContinuousOn (fun z : ℂ => (F z).im) U :=
    fun z hz => (Complex.continuous_im.continuousAt.comp (H.analytic z hz.1).continuousAt).continuousWithinAt
  obtain ⟨b,hb,hb',hp⟩ := H.sample ha hr
  intro z hz hz'
  by_contra! hbad
  obtain ⟨c,hh,he⟩ := hu.intermediate_value (show z ∈ U from ⟨hz,hz'⟩)
    (show b ∈ U from ⟨hb,hb'⟩) hc ⟨hbad,hp.le⟩
  change (F c).im = 0 at he
  have hf : F (star c) = F c := by
    rw [H.reflection hr c hh.1]
    exact Complex.ext rfl (show -(F c).im = (F c).im by rw [he,neg_zero])
  have ht := congrArg Complex.im (H.inj (star_mem_initialRegion hh.1) hh.1 hf)
  change -c.im = c.im at ht
  linarith [show 0 < c.im from hh.2]

end Short.Kneser
