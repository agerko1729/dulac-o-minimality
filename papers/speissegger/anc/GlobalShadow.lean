module

public import GlobalOrbit
public import GlobalFollow

@[expose] public section
noncomputable section
open Set DulacOmin
namespace Speissegger.GlobalSections
open Question
open FamilyQuestion (fibre Given Names)
set_option autoImplicit false

open Filter Topology
open CycleQuestion (Orbit LimitCycle Periodic)
variable {X : Plane → Plane} {S C D U V : Set Plane} {x y : Plane}

theorem moving_param (hc : Moving X C) (hx : x ∈ C) (hy : y ∈ C) :
    ∃ (f : ℝ → Plane) (T : ℝ), 0 < T ∧ f 0 = x ∧ f T = y ∧
      (∀ t, HasDerivAt f (X (f t)) t) ∧ ∀ t, f t ∈ C := by
  obtain ⟨η,hd,⟨q,hq,hp⟩,_,rfl⟩ := hc.1
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  let f := fun t => η (t+a)
  have h : Function.Periodic f q := by
    intro t; change η (t+q+a) = η (t+a)
    rw [add_right_comm,hp]
  obtain ⟨t,ht,he⟩ := h.exists_mem_Ico₀ hq (b-a)
  refine ⟨f,t+q,add_pos_of_nonneg_of_pos ht.1 hq,by simp [f],?_,
    Dulac.solution_shift hd a,fun _ => mem_range_self _⟩
  rw [h,← he]
  simp only [f,sub_add_cancel]

theorem crossing_times {q : ℝ → ℝ} {v t : ℝ} {I : Set ℝ}
    (hd : HasDerivAt q v t) (hn : v ≠ 0) (h₀ : q t = 0) (hi : I ∈ 𝓝 t) :
    (∃ s ∈ I, q s < 0) ∧ (∃ s ∈ I, 0 < q s) := by
  constructor
  · by_contra! h
    have hm : IsLocalMin q t := eventually_of_mem hi fun _ hs => h₀.symm ▸ h _ hs
    exact hn (hm.hasDerivAt_eq_zero hd)
  by_contra! h
  have hm : IsLocalMax q t := eventually_of_mem hi fun _ hs => h₀.symm ▸ h _ hs
  exact hn (hm.hasDerivAt_eq_zero hd)

/-- Nearby periodic solutions cross the transversal nearby. If this
crossing closes a loop, their whole orbit stays in the chosen open set. -/
theorem shadow (hr : COne.Regular X) (hs : Transversal X S) (hc : Moving X C)
    (hx : x ∈ C) (hy : y ∈ C) (hy' : y ∈ S) (hu : IsOpen U) (hU : C ⊆ U) (hv : V ∈ 𝓝 y) :
    ∀ᶠ z in 𝓝 x, ∀ D, Moving X D → z ∈ D →
      ∃ p ∈ D ∩ S, p ∈ V ∧ (p = z → D ⊆ U) := by
  obtain ⟨f,T,hT,h₀,h₁,hd,hm⟩ := moving_param hc hx hy
  obtain ⟨I,p,ho,_,hp,_,he,ht⟩ := hs
  obtain ⟨u,hi,rfl⟩ := he ▸ hy'
  let g := fun z : Plane => p z.1 - z.2
  let O := interior V ∩ (Prod.fst ⁻¹' I)
  have hO : IsOpen O := isOpen_interior.inter (ho.preimage continuous_fst)
  have hOm : f T ∈ O := h₁.symm ▸ ⟨mem_interior_iff_mem_nhds.mpr hv,hi⟩
  have hgc (z : Plane) (hz : z ∈ O) : ContinuousAt g z :=
    ((hp _ hz.2).continuousAt.comp continuousAt_fst).sub continuousAt_snd
  have hA := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt T (hd T)
  have hB := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt T (hd T)
  have hder : HasDerivAt (fun t => g (f t)) (deriv p u * (X (u,p u)).1 - (X (u,p u)).2) T := by
    have hh := ((hp _ hOm.2).hasDerivAt.comp T hA).sub hB
    change HasDerivAt (fun t => g (f t)) (deriv p (f T).1 * (X (f T)).1 - (X (f T)).2) T at hh
    rwa [h₁] at hh
  have hn : deriv p u * (X (u,p u)).1 - (X (u,p u)).2 ≠ 0 := by rw [mul_comm]; exact ht _ hi
  have cf : Continuous f := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  obtain ⟨l,r,hlr,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (inter_mem (Ioi_mem_nhds hT) (cf.continuousAt (hO.mem_nhds hOm)))
  obtain ⟨⟨s,hs,hneg⟩,⟨t,ht',hpos⟩⟩ := crossing_times hder hn (by simp [h₁,g]) (isOpen_Ioo.mem_nhds hlr)
  let J := uIcc s t
  have hJ : J ⊆ Ioo l r := ordConnected_Ioo.uIcc_subset hs ht'
  have hj : J ⊆ Icc 0 r := fun _ h => ⟨(hsub (hJ h)).1.le,(hJ h).2.le⟩
  have hC : Dulac.IsPeriodicOrbit X C := hc.1
  obtain ⟨d,hd',hd''⟩ := hC.isCompact.exists_thickening_subset_open hu hU
  obtain ⟨e,he',he''⟩ := (isCompact_uIcc.image cf).exists_thickening_subset_open hO
    (show f '' J ⊆ O from image_subset_iff.mpr fun _ h => (hsub (hJ h)).2)
  obtain ⟨a,ha,ha'⟩ := Metric.mem_nhds_iff.mp ((hgc _ (hsub hs).2) (Iio_mem_nhds hneg))
  obtain ⟨b,hb,hb'⟩ := Metric.mem_nhds_iff.mp ((hgc _ (hsub ht').2) (Ioi_mem_nhds hpos))
  have hnear := follow (live_open hr) (fun _ h => hr _ h.2) hC.isCompact hc.2 hd hm
    (lt_min hd' (lt_min he' (lt_min ha hb))) r
  rw [h₀] at hnear
  filter_upwards [hnear] with z hz
  intro D hD hz'
  obtain ⟨f',_,_,h₀',_,hd₁,hm'⟩ := moving_param hD hz' hz'
  have hh (t) (h : t ∈ Icc 0 r) := hz f' h₀' hd₁ t h
  have hdist (t) (h : t ∈ Icc 0 r) : dist (f' t) (f t) < d ∧ dist (f' t) (f t) < e ∧
      dist (f' t) (f t) < a ∧ dist (f' t) (f t) < b := by simpa only [lt_min_iff] using hh t h
  have hgood (q) (h : q ∈ J) : f' q ∈ O :=
    he'' (Metric.mem_thickening_iff.mpr ⟨f q,mem_image_of_mem _ h,(hdist _ (hj h)).2.1⟩)
  have hα : g (f' s) < 0 := ha' (hdist _ (hj left_mem_uIcc)).2.2.1
  have hβ : 0 < g (f' t) := hb' (hdist _ (hj right_mem_uIcc)).2.2.2
  have hcont : ContinuousOn (fun q => g (f' q)) J :=
    fun q h => ((hgc _ (hgood q h)).comp (hd₁ q).continuousAt).continuousWithinAt
  obtain ⟨q,hq,hq'⟩ := ordConnected_uIcc.isPreconnected.intermediate_value
    left_mem_uIcc right_mem_uIcc hcont (show (0:ℝ) ∈ Icc _ _ from ⟨hα.le,hβ.le⟩)
  have hiq : f' q ∈ S := by
    rw [he]
    exact ⟨_,(hgood q hq).2,Prod.ext rfl (sub_eq_zero.mp hq')⟩
  refine ⟨f' q,⟨hm' _,hiq⟩,interior_subset (hgood _ hq).1,fun heq => ?_⟩
  have hq₀ : 0 < q := (hsub (hJ hq)).1
  let E := f' '' Ico 0 q
  have hE : Moving X E :=
    ⟨Dulac.periodicOrbit_of_closed hq₀ (heq.trans h₀'.symm) (fun t _ => hd₁ t) (hD.2 (hm' 0)).2,
      image_subset_iff.mpr fun _ _ => hD.2 (hm' _)⟩
  rw [moving_unique hr hD hE ⟨_,hm' 0,0,left_mem_Ico.mpr hq₀,rfl⟩]
  rintro _ ⟨v,hv,rfl⟩
  exact hd'' (Metric.mem_thickening_iff.mpr ⟨f v,hm _,(hdist _ ⟨hv.1,hv.2.le.trans (hj hq).2⟩).1⟩)

end Speissegger.GlobalSections
