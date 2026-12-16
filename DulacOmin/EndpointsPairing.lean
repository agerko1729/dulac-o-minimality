module

public import DulacOmin.EndpointsOutlet
public import DulacOmin.EndpointsAxes

@[expose] public section

/-!
# Pairing the two analytic sections

The continuous product label sends the outlet onto a one-sided
neighborhood of zero. Transversality makes the matching outlet point
unique. Convergence of the transition follows even though the chart
coordinates may have no smoothness at the axes.
-/

noncomputable section
open Set Function Filter Topology Dulac
namespace DulacOmin.Transport.Model.Sector

variable {X : Plane → Plane} {o : Plane} (C : Sector X o) {i j : ℝ → Plane}

structure Gates (i j : ℝ → Plane) : Prop where
  inlet : ∃ a ∈ Ioc 0 1, i 0 = C.chart (0,a)
  outlet : ∃ b ∈ Ioc 0 1, j 0 = C.chart (b,0)
  inAnalytic : AnalyticAt ℝ i 0
  outAnalytic : AnalyticAt ℝ j 0
  inSide : ∀ᶠ x in 𝓝[>] (0:ℝ), i x ∈ C.inside
  outSide : ∀ᶠ x in 𝓝[>] (0:ℝ), j x ∈ C.inside
  transverse : det (X (j 0)) (deriv j 0) ≠ 0

theorem coord_limit (hi : ContinuousAt i 0) (hm : ∀ᶠ x in 𝓝[>] (0:ℝ), i x ∈ C.inside)
    (h₀ : i 0 ∈ C.region) : Tendsto (C.coord ∘ i) (𝓝[>] 0) (𝓝 (C.coord (i 0))) := by
  apply (C.continuous_coord _ h₀).tendsto.comp
  exact tendsto_nhdsWithin_iff.mpr ⟨hi.tendsto.mono_left nhdsWithin_le_nhds,hm.mono fun _ h => h.1⟩

variable {C}

theorem Gates.approaching (h : C.Gates i j) : Approaching X o (i 0) (j 0) := by
  obtain ⟨a,ha,h₀⟩ := h.inlet
  obtain ⟨b,hb,h₁⟩ := h.outlet
  rw [h₀,h₁]
  exact C.axes ha hb

theorem Gates.matches (h : C.Gates i j) :
    ∃ J ∈ 𝓝 (0:ℝ), InjOn j J ∧ InjOn (C.label ∘ j) (J ∩ j ⁻¹' C.inside) ∧
      ∃ f : ℝ → ℝ, Tendsto f (𝓝[>] 0) (𝓝[>] 0) ∧
        ∀ᶠ u in 𝓝[>] (0:ℝ), f u ∈ J ∧ i u ∈ C.inside ∧ j (f u) ∈ C.inside ∧
          Before (C.coord (i u)) (C.coord (j (f u))) := by
  obtain ⟨a,ha,h₀⟩ := h.inlet
  obtain ⟨b,hb,h₁⟩ := h.outlet
  have hi₀ : i 0 ∈ C.region := ⟨_,vertical ha,h₀.symm⟩
  have hj₀ : j 0 ∈ C.region := ⟨_,horizontal hb,h₁.symm⟩
  have hi : C.coord (i 0) = (0,a) := by rw [h₀,C.left _ (vertical ha).1]
  have hj : C.coord (j 0) = (b,0) := by rw [h₁,C.left _ (horizontal hb).1]
  have hilt := C.coord_limit h.inAnalytic.continuousAt h.inSide hi₀
  have hjlt := C.coord_limit h.outAnalytic.continuousAt h.outSide hj₀
  rw [hi] at hilt
  rw [hj] at hjlt
  obtain ⟨J,hJ,hji,hc⟩ := C.outlet h.outAnalytic hj₀ h.transverse
  let S := J ∩ j ⁻¹' C.inside
  let M := C.label ∘ i
  let N := C.label ∘ j
  have hzero : N 0 = 0 := by simp [N,label,level,hj]
  have hM : Tendsto M (𝓝[>] 0) (𝓝 0) := by
    have hl : Continuous level := continuous_fst.mul continuous_snd
    simpa [M,label,level,Function.comp_def] using (hl.tendsto (0,a)).comp hilt
  let f := fun u => invFunOn N S (M u)
  have hk (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ u in 𝓝[>] (0:ℝ), f u ∈ Ioo 0 ε ∧ f u ∈ S ∧ N (f u) = M u := by
    have he : ∀ᶠ v in 𝓝[>] (0:ℝ), v ∈ S ∧ AnalyticAt ℝ j v := by
      filter_upwards [nhdsWithin_le_nhds hJ,h.outSide,
        h.outAnalytic.eventually_analyticAt.filter_mono nhdsWithin_le_nhds] with v hj hv ha
      exact ⟨⟨hj,hv⟩,ha⟩
    obtain ⟨d,hd,hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp he
    obtain ⟨z,hz,hz'⟩ := exists_between (lt_min hd hε)
    have hm (v) (hv : v ∈ Ioc 0 z) : v ∈ S ∧ AnalyticAt ℝ j v :=
      hsub ⟨hv.1,hv.2.trans_lt (hz'.trans_le (min_le_left _ _))⟩
    have hpos : 0 < N z := (hm z ⟨hz,le_rfl⟩).1.2.2
    have htemp (v) (hv : v ∈ Icc 0 z) : j v ∈ C.region ∧ AnalyticAt ℝ j v := by
      rcases hv.1.eq_or_lt with rfl | hlt
      · exact ⟨hj₀,h.outAnalytic⟩
      have h' := hm _ ⟨hlt,hv.2⟩
      exact ⟨h'.1.2.1,h'.2⟩
    have hN : ContinuousOn N (Icc 0 z) := C.continuous_label.comp
      (fun _ h => (htemp _ h).2.continuousAt.continuousWithinAt) (fun _ h => (htemp _ h).1)
    filter_upwards [h.inSide,hM.eventually (eventually_lt_nhds hpos)] with u hu hm'
    have hpos' : 0 < M u := hu.2
    obtain ⟨v,hv,he⟩ := intermediate_value_Icc hz.le hN (show M u ∈ Icc (N 0) (N z) from
      ⟨hzero.symm ▸ hpos'.le,hm'.le⟩)
    have hv' : 0 < v := hv.1.lt_of_ne (fun he' => hpos'.ne (hzero.symm.trans (he' ▸ he)))
    have hs := (hm v ⟨hv',hv.2⟩).1
    have heq : f u = v := by
      change invFunOn N S (M u) = v
      rw [← he]
      exact hc.leftInvOn_invFunOn hs
    rw [heq]
    exact ⟨⟨hv',hv.2.trans_lt (hz'.trans_le (min_le_right _ _))⟩,hs,he⟩
  have hf : Tendsto f (𝓝[>] 0) (𝓝[>] 0) := by
    intro V hv
    obtain ⟨ε,hε,hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hv
    exact (hk ε hε).mono (fun _ h => hsub h.1)
  refine ⟨J,hJ,hji,hc,f,hf,?_⟩
  have hl := (continuous_fst.tendsto ((0:ℝ),a)).comp hilt
  have hr := (continuous_fst.tendsto (b,(0:ℝ))).comp (hjlt.comp hf)
  filter_upwards [hk 1 zero_lt_one,h.inSide,hl.eventually_lt hr hb.1] with u hu hi hl
  exact ⟨hu.2.1.1,hi,hu.2.1.2,.inr ⟨(C.inside_pos hi).1,hl,hu.2.2.symm⟩⟩

end DulacOmin.Transport.Model.Sector
