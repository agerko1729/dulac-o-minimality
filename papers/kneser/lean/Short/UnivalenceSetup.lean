import Short.TilingSymmetry
import Short.TilingConverse
import Short.TilingProper
import Mathlib.Analysis.Complex.OpenMapping

noncomputable section
namespace Short.Kneser
open Set Filter Function Metric
open scoped Topology

/-- A holomorphic coordinate without an injectivity or covering premise. -/
structure EndMap (L : ℂ) (F : ℂ → ℂ) : Prop where
  pt : IsUpperFixed L
  analytic : AnalyticOnNhd ℂ F (initialRegion L)
  real : ∀ x ∈ Icc L.re (Real.exp L.re), (F x).im = 0
  edge : ∀ z : ℂ, z.re = L.re → ‖z‖ < ‖L‖ → F (Complex.exp z) = F z + 1
  top : Tendsto (fun z => (F z).im) (𝓝[initialRegion L] L) atTop

variable {L : ℂ} {F : ℂ → ℂ}

theorem IsUpperFixed.on_segment (pt : IsUpperFixed L) {x : ℝ}
    (hx : x ∈ Icc L.re (Real.exp L.re)) : (x : ℂ) ∈ initialRegion L := by
  apply pt.subset_initialRegion
  rcases eq_or_lt_of_le hx.2 with rfl|h
  · exact mem_insert _ _
  · exact mem_insert_of_mem _ (pt.re.mem_real ⟨hx.1,h⟩)

theorem EndMap.seam (H : EndMap L F) (z : ℂ) (ht : z ∈ tile L.re) (hr : z.re = L.re) :
    ∀ᶠ w in 𝓝 z, F (Complex.exp w) = F w + 1 := by
  have hx : AnalyticAt ℂ (F ∘ Complex.exp) z :=
    (H.analytic _ (H.pt.exp_seam ht hr)).comp analyticAt_cexp
  have hy : AnalyticAt ℂ (fun w => F w + 1) z :=
    (H.analytic _ (H.pt.tile_subset ht)).add analyticAt_const
  have hh : z ∈ closure ({w | F (Complex.exp w) = F w + 1} \ {z}) := by
    let u := fun t : ℝ => z + (t : ℂ) * Complex.I
    have hc : Continuous u := continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    have hu : Tendsto u (𝓝[>] 0) (𝓝 z) := by
      simpa [u] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    apply mem_closure_of_tendsto hu
    have hb : ∀ᶠ w in 𝓝 z, ‖w‖ < ‖L‖ :=
      continuous_norm.continuousAt.eventually_lt continuousAt_const (ht.2.trans_eq H.pt.radius.symm)
    filter_upwards [hu.eventually hb,eventually_mem_nhdsWithin] with t ht hp
    exact ⟨H.edge _ (by simp [u,hr]) ht,by simp [u,(show 0 < t from hp).ne']⟩
  exact (hx.frequently_eq_iff_eventually_eq hy).mp
    (mem_closure_ne_iff_frequently_within.mp hh)

theorem EndMap.step (H : EndMap L F) : F (Real.exp L.re) = F L.re + 1 := by
  rw [Complex.ofReal_exp]
  exact (H.seam _ H.pt.mem_real_left rfl).self_of_nhds

theorem EndMap.reflect (H : EndMap L F) (z : ℂ) (hz : z ∈ initialRegion L) :
    F (star z) = star (F z) := by
  let G := fun z : ℂ => star (F (star z))
  have hg : AnalyticOnNhd ℂ G (initialRegion L) := by
    intro w hw
    apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
    have he := (H.analytic _ (star_mem_initialRegion hw)).eventually_analyticAt
    filter_upwards [(continuous_star.tendsto w).eventually he] with y hy
    have hd := hy.differentiableAt.conj_conj
    change DifferentiableAt ℂ G (star (star y)) at hd
    rwa [star_star] at hd
  have hh : (L.re : ℂ) ∈ closure ({z | F z = G z} \ {(L.re : ℂ)}) := by
    have ht : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[>] L.re) (𝓝 (L.re : ℂ)) :=
      (Complex.continuous_ofReal.tendsto _).mono_left nhdsWithin_le_nhds
    apply mem_closure_of_tendsto ht
    have hl : L.re < Real.exp L.re := by linarith [Real.add_one_le_exp L.re]
    filter_upwards [(eventually_lt_nhds hl).filter_mono nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin] with y hy hy'
    have hy'' : L.re < y := hy'
    have hreal := H.real y ⟨hy''.le,hy.le⟩
    have eq : F y = star (F y) :=
      Complex.ext rfl (show (F y).im = -(F y).im by rw [hreal,neg_zero])
    exact ⟨by simpa [G] using eq,by simpa using hy''.ne'⟩
  have he := H.analytic.eqOn_of_preconnected_of_mem_closure hg H.pt.convex.isPreconnected
    (H.pt.tile_subset H.pt.mem_real_left) hh hz
  simpa only [G,star_star] using (congrArg star he).symm

theorem EndMap.nonconstant (H : EndMap L F) {z : ℂ} (hz : z ∈ initialRegion L) :
    ¬ ∀ᶠ w in 𝓝 z, F w = F z := by
  intro hc
  have he := H.analytic.eqOn_of_preconnected_of_eventuallyEq
    (show AnalyticOnNhd ℂ (fun _ : ℂ => F z) _ from fun _ _ => analyticAt_const)
    H.pt.convex.isPreconnected hz hc
  have h1 := he (H.pt.tile_subset H.pt.mem_real_left)
  have h2 := he (H.pt.subset_initialRegion (mem_insert _ _))
  rw [H.step,h1] at h2
  exact one_ne_zero (add_eq_left.mp h2)

theorem EndMap.open_at (H : EndMap L F) {z : ℂ} (hz : z ∈ initialRegion L) :
    𝓝 (F z) ≤ Filter.map F (𝓝 z) :=
  (H.analytic _ hz).eventually_constant_or_nhds_le_map_nhds.resolve_left (H.nonconstant hz)

theorem EndMap.near (H : EndMap L F)
    {z : ℂ} (hz : z ∈ tile L.re) :
    ∀ᶠ w in 𝓝 z, ‖w‖ < Real.exp L.re ∧
      (w.re ≤ L.re → Complex.exp w ∈ initialRegion L ∧ F (Complex.exp w) = F w + 1) := by
  have hb : ∀ᶠ w in 𝓝 z, ‖w‖ < Real.exp L.re :=
    continuous_norm.continuousAt.eventually_lt continuousAt_const hz.2
  rcases eq_or_lt_of_le hz.1 with he | hlt
  · have hh := H.pt.re.exp_re hz he.symm
    have hq : ∀ᶠ w in 𝓝 z, L.re < (Complex.exp w).re :=
      continuousAt_const.eventually_lt
        (Complex.continuous_re.comp Complex.continuous_exp).continuousAt hh
    filter_upwards [hb, hq, H.seam z hz he.symm] with w hw hq' hF'
    refine ⟨hw, fun hwa => ⟨⟨hq'.le, ?_, ?_, ?_⟩, hF'⟩⟩
    · rwa [Complex.norm_exp,H.pt.radius,Real.exp_le_exp]
    · exact fun e => hq'.ne' (congrArg Complex.re e)
    · exact fun e => hq'.ne' ((congrArg Complex.re e).trans (show (star L).re = L.re from rfl))
  · have hq : ∀ᶠ w in 𝓝 z, L.re < w.re :=
      continuousAt_const.eventually_lt Complex.continuous_re.continuousAt hlt
    filter_upwards [hb, hq] with w hw hq'
    exact ⟨hw, fun hwa => (hq'.not_ge hwa).elim⟩

theorem EndMap.fold_mem (H : EndMap L F) (k : ℤ) {z : ℂ} (hz : z ∈ tile L.re) :
    ∀ᶠ w in 𝓝 z, foldPoint L.re k w ∈ fiber L.re F (F w + k) := by
  filter_upwards [H.near hz] with w hw
  rcases lt_or_ge w.re L.re with h|h
  · rw [foldPoint,ite_eq_left h]
    have h' := hw.2 h.le
    refine ⟨⟨h'.1.1,?_⟩,?_⟩
    · change ‖Complex.exp w‖ < _
      rwa [Complex.norm_exp,Real.exp_lt_exp]
    · change F (Complex.exp w) + ↑(k-1) = _
      rw [h'.2, Int.cast_sub,Int.cast_one]
      ring
  · rw [foldPoint,ite_eq_right h.not_gt]
    exact ⟨⟨h,hw.1⟩,rfl⟩

end Short.Kneser
