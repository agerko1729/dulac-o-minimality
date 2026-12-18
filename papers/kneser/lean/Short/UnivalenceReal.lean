import Short.UnivalenceMinimum
import Mathlib.Analysis.Calculus.DSlope

noncomputable section
namespace Short.Kneser
open Set Filter Function Metric
open scoped Topology

variable {L : ℂ} {F : ℂ → ℂ}

private def fReal (F : ℂ → ℂ) (x : ℝ) : ℝ := (F x).re

private theorem diff (H : EndMap L F) {x : ℝ} (hx : x ∈ Icc L.re (Real.exp L.re)) :
    HasDerivAt (fReal F) (deriv F (x : ℂ)).re x :=
  (H.analytic _ (H.pt.on_segment hx)).differentiableAt.hasDerivAt.real_of_complex

private theorem slope (H : EndMap L F) {x : ℝ} (hx : x ∈ Ioo L.re (Real.exp L.re)) :
    0 ≤ (deriv F (x : ℂ)).re := by
  have hm := H.pt.re.mem_real ⟨hx.1.le,hx.2⟩
  have hd := (H.analytic _ (H.pt.tile_subset hm)).differentiableAt
  have hs : ContinuousAt (fun z : ℂ => (dslope F x z).re) x :=
    Complex.continuous_re.continuousAt.comp (continuousAt_dslope_same.mpr hd)
  by_contra! hn
  have hneg : ∀ᶠ z in 𝓝 (x : ℂ), (dslope F x z).re < 0 :=
    hs.eventually_lt continuousAt_const (by rwa [dslope_same])
  have hb : ∀ᶠ z in 𝓝 (x : ℂ), ‖z‖ < Real.exp L.re :=
    continuous_norm.continuousAt.eventually_lt continuousAt_const hm.2
  let t := fun y : ℝ => (x : ℂ) + (y : ℂ) * Complex.I
  have hc : Continuous t := continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have ht : Tendsto t (𝓝[>] 0) (𝓝 (x : ℂ)) := by
    simpa [t] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨y,⟨hy,hny⟩,hpy⟩ := ((ht.eventually (hneg.and hb)).and eventually_mem_nhdsWithin).exists
  change 0 < y at hpy
  have he := congrArg Complex.im (sub_smul_dslope F (x : ℂ) (t y))
  have hh : (F (t y)).im = y * (dslope F x (t y)).re := by
    simpa [smul_eq_mul,Complex.mul_im,t,H.real x ⟨hx.1.le,hx.2.le⟩] using he.symm
  have hpos := H.positive (z:=t y) (H.pt.tile_subset ⟨by simpa [t] using hx.1.le,hny⟩)
    (by simpa [t] using hpy)
  rw [hh] at hpos
  exact hpos.asymm (mul_neg_of_pos_of_neg hpy hy)

/-- The restriction is monotone by the upper-half sign and has no constant
subinterval by the identity principle. -/
private theorem mono (H : EndMap L F) : StrictMonoOn (fReal F) (Icc L.re (Real.exp L.re)) := by
  let S := Icc L.re (Real.exp L.re)
  have hd : DifferentiableOn ℝ (fReal F) S :=
    fun x hx => (diff H hx).differentiableAt.differentiableWithinAt
  have hm : MonotoneOn (fReal F) S := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) hd.continuousOn (hd.mono interior_subset) ?_
    intro x hx
    rw [(diff H (interior_subset hx)).deriv]
    exact slope H (by simpa only [S,interior_Icc] using hx)
  intro x hx y hy hxy
  rcases eq_or_lt_of_le (hm hx hy hxy.le) with he | he
  · have hh : (x : ℂ) ∈ closure ({z | F z = F x} \ {(x : ℂ)}) := by
      have ht : Tendsto (fun z : ℝ => (z : ℂ)) (𝓝[>] x) (𝓝 (x : ℂ)) :=
        (Complex.continuous_ofReal.tendsto _).mono_left nhdsWithin_le_nhds
      apply mem_closure_of_tendsto ht
      filter_upwards [(eventually_lt_nhds hxy).filter_mono nhdsWithin_le_nhds,
        eventually_mem_nhdsWithin] with z hz hxz
      have h : x < z := hxz
      have hS : z ∈ S := ⟨hx.1.trans h.le,hz.le.trans hy.2⟩
      have hre := le_antisymm ((hm hS hy hz.le).trans_eq he.symm) (hm hx hS h.le)
      exact ⟨Complex.ext hre ((H.real _ hS).trans (H.real _ hx).symm),by simpa using h.ne'⟩
    have hz := H.pt.on_segment hx
    have hc := ((H.analytic _ hz).frequently_eq_iff_eventually_eq
      (g:=fun _ => F x) analyticAt_const).mp (mem_closure_ne_iff_frequently_within.mp hh)
    exact (H.nonconstant hz hc).elim
  · exact he

/-- The open-and-closed argument starts with a regular singleton fibre. -/
def SimpleValues (L : ℂ) (F : ℂ → ℂ) : Set ℂ :=
  {y | ∃ p ∈ fiber L.re F y, deriv F p.1 ≠ 0 ∧ ∀ q ∈ fiber L.re F y, q = p}

theorem EndMap.simple_nonempty (H : EndMap L F) : (SimpleValues L F).Nonempty := by
  let a := L.re
  have hab : a < Real.exp a := by linarith [Real.add_one_le_exp a]
  have hd : DifferentiableOn ℝ (fReal F) (Icc a (Real.exp a)) :=
    fun x hx => (diff H hx).differentiableAt.differentiableWithinAt
  obtain ⟨x,hx,hs⟩ := exists_deriv_eq_slope (fReal F) hab hd.continuousOn (hd.mono Ioo_subset_Icc_self)
  have hx' : x ∈ Icc a (Real.exp a) := ⟨hx.1.le,hx.2.le⟩
  have hstep : fReal F (Real.exp a) = fReal F a + 1 := by
    exact congrArg Complex.re H.step
  have hz : deriv F (x : ℂ) ≠ 0 := by
    rw [(diff H hx').deriv,hstep,add_sub_cancel_left] at hs
    intro e
    rw [e,Complex.zero_re] at hs
    exact (div_pos zero_lt_one (sub_pos.mpr hab)).ne hs
  refine ⟨F x, ((x : ℂ), (0 : ℤ)),⟨H.pt.re.mem_real ⟨hx.1.le,hx.2⟩,by simp⟩,hz,?_⟩
  rintro ⟨z,k⟩ hz
  have hzH : z ∈ initialRegion L := H.pt.tile_subset hz.1
  have he : F z + (k : ℂ) = F x := hz.2
  have hi : (F z).im = 0 := by simpa [H.real _ hx'] using congrArg Complex.im he
  have hz' := H.real_input hzH hi
  have hv : fReal F z.re + (k : ℝ) = fReal F x := by
    rw [← hz'] at he
    simpa [fReal] using congrArg Complex.re he
  have hseg : z.re ∈ Icc a (Real.exp a) := H.pt.segment_of_region hzH
  have hlow : a ∈ Icc a (Real.exp a) := ⟨le_rfl,hab.le⟩
  have hhigh : Real.exp a ∈ Icc a (Real.exp a) := ⟨hab.le,le_rfl⟩
  have hm := mono H
  have hk : k = 0 := by
    have hl : (-1 : ℝ) < k := by linarith [hm hlow hx' hx.1,hm.monotoneOn hseg hhigh hseg.2]
    have hh : (k : ℝ) < 1 := by linarith [hm hx' hhigh hx.2,hm.monotoneOn hlow hseg hseg.1]
    have hk1 : (-1 : ℤ) < k := by exact_mod_cast hl
    have hk2 : k < 1 := by exact_mod_cast hh
    omega
  rw [hk,Int.cast_zero,add_zero] at hv
  rw [hk,←hz',hm.injOn hseg hx' hv]

end Short.Kneser
