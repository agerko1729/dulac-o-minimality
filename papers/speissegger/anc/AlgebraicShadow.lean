module

public import GlobalShadow
public import GlobalReturn

@[expose] public section
noncomputable section
open Set DulacOmin
namespace Speissegger.AlgebraicSections
open Question
open FamilyQuestion (fibre Given Names)
set_option autoImplicit false

open Filter Topology
open Sphere (paint read visible chartField)
variable {X : Space → Space} {C U V : Set Space} {x y n : Space} {S : Set Plane}

theorem follow {f : ℝ → Space} {ε : ℝ} (h : ContDiff ℝ 1 X)
    (hf : ∀ t, HasDerivAt f (X (f t)) t) (hr : ∀ t, f t ∈ sphere) (he : 0 < ε) (T : ℝ) :
    ∀ᶠ z in 𝓝 (f 0), ∀ g : ℝ → Space, g 0 = z → (∀ t, HasDerivAt g (X (g t)) t) →
      (∀ t, g t ∈ sphere) → ∀ t ∈ Icc 0 T, dist (g t) (f t) < ε := by
  obtain ⟨L,hL⟩ : ∃ L, LipschitzOnWith L X sphere := by
    apply LocallyLipschitzOn.exists_lipschitzOnWith_of_compact Sphere.globe_compact
    intro z _
    obtain ⟨k,V,hV,hk⟩ := (h.contDiffAt (x := z)).exists_lipschitzOnWith
    exact ⟨k,V,nhdsWithin_le_nhds hV,hk⟩
  have hnear : ∀ᶠ z in 𝓝 (f 0), dist z (f 0) * Real.exp (L*T) < ε :=
    ((continuousAt_id.dist continuousAt_const).mul continuousAt_const).eventually_lt continuousAt_const
      (by simpa using he)
  filter_upwards [hnear] with z hz
  intro g h₀ hg hm t ht
  have cf : Continuous f := continuous_iff_continuousAt.mpr fun q => (hf q).continuousAt
  have cg : Continuous g := continuous_iff_continuousAt.mpr fun q => (hg q).continuousAt
  have hd := dist_le_of_trajectories_ODE_of_mem (v := fun _ => X) (s := fun _ => sphere)
    (fun _ _ => hL) cg.continuousOn (fun t _ => (hg t).hasDerivWithinAt) (fun t _ => hm t)
    cf.continuousOn (fun t _ => (hf t).hasDerivWithinAt) (fun t _ => hr t) le_rfl t ht
  rw [sub_zero,h₀] at hd
  have hb : Real.exp (L*t) ≤ Real.exp (L*T) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 L.coe_nonneg)
  exact (hd.trans (mul_le_mul_of_nonneg_left hb dist_nonneg)).trans_lt hz

theorem param (hc : SphereCycles.Orbit X C) (hx : x ∈ C) (hy : y ∈ C) :
    ∃ (f : ℝ → Space) (T : ℝ), 0 < T ∧ f 0 = x ∧ f T = y ∧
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


/-- A nearby periodic orbit crosses nearby. Closing a loop at that
crossing keeps the entire orbit inside a prescribed open neighbourhood. -/
theorem shadow (hn : n ∈ sphere) (hr : ContDiff ℝ 1 X)
    (hreg : ∀ m ∈ sphere, LocallyLipschitz (chartField m X))
    (hs : Cycles.Section (chartField n X) S) (hc : SphereCycles.Orbit X C)
    (hx : x ∈ C) (hy : y ∈ C) (hy' : y ∈ paint n '' S) (hu : IsOpen U) (hU : C ⊆ U) (hv : V ∈ 𝓝 y) :
    ∀ᶠ z in 𝓝 x, ∀ D, SphereCycles.Orbit X D → z ∈ D →
      ∃ p ∈ D ∩ paint n '' S, p ∈ V ∧ (p = z → D ⊆ U) := by
  obtain ⟨f,T,hT,h₀,h₁,hd,hm⟩ := param hc hx hy
  obtain ⟨u,hi,rfl⟩ := hy'
  have hvp := Sphere.paint_visible hn u
  obtain ⟨q,hq,hn',hout⟩ := hs.event hi
  have he : read n (f T) = u := (congrArg (read n) h₁).trans (Sphere.read_paint hn _)
  let g := fun p => q (read n p) - q u
  have hgan : AnalyticAt ℝ g (paint n u) :=
    (hq.comp_of_eq (Sphere.analytic_read hn hvp) (Sphere.read_paint hn u)).sub analyticAt_const
  let P := {p ∈ V | ContinuousAt g p ∧ (p ∈ sphere → g p = 0 → p ∈ paint n '' S)}
  let O := interior P
  have hO : IsOpen O := isOpen_interior
  have hOm : f T ∈ O := by
    rw [h₁]
    apply mem_interior_iff_mem_nhds.mpr
    have hnear := (Sphere.analytic_read hn hvp).continuousAt.tendsto.eventually
      (show ∀ᶠ z in 𝓝 (read n (paint n u)), q z = q u → z ∈ S by rwa [Sphere.read_paint hn])
    filter_upwards [hv,hgan.eventually_analyticAt,hnear,isOpen_compl_singleton.mem_nhds hvp.2]
      with p hv hga he hp
    exact ⟨hv,hga.continuousAt,fun hm hh => ⟨_,he (sub_eq_zero.mp hh),Sphere.paint_read hn ⟨hm,hp⟩⟩⟩
  have hgc (z : Space) (hz : z ∈ O) : ContinuousAt g z := (interior_subset hz).2.1
  have hder : HasDerivAt (fun t => g (f t)) (fderiv ℝ q u (chartField n X u)) T := by
    have hh := Sphere.read_deriv hn (hd T) (h₁.symm ▸ hvp)
    have h := (show AnalyticAt ℝ q (read n (f T)) from he.symm ▸ hq).differentiableAt.hasFDerivAt
    have h' := (h.comp_hasDerivAt T hh).sub_const (q u)
    rwa [he] at h'
  have hzero : g (f T) = 0 := by simp only [g,he,sub_self]
  have cf : Continuous f := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  obtain ⟨l,r,hlr,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (inter_mem (Ioi_mem_nhds hT) (cf.continuousAt (hO.mem_nhds hOm)))
  obtain ⟨⟨s,hs,hneg⟩,⟨t,ht',hpos⟩⟩ := GlobalSections.crossing_times hder hn' hzero (isOpen_Ioo.mem_nhds hlr)
  let J := uIcc s t
  have hJ : J ⊆ Ioo l r := ordConnected_Ioo.uIcc_subset hs ht'
  have hj : J ⊆ Icc 0 r := fun _ h => ⟨(hsub (hJ h)).1.le,(hJ h).2.le⟩
  have hC : Dulac.IsPeriodicOrbit X C := hc.1
  obtain ⟨d,hd',hd''⟩ := hC.isCompact.exists_thickening_subset_open hu hU
  obtain ⟨e,he',he''⟩ := (isCompact_uIcc.image cf).exists_thickening_subset_open hO
    (show f '' J ⊆ O from image_subset_iff.mpr fun _ h => (hsub (hJ h)).2)
  obtain ⟨a,ha,ha'⟩ := Metric.mem_nhds_iff.mp ((hgc _ (hsub hs).2) (Iio_mem_nhds hneg))
  obtain ⟨b,hb,hb'⟩ := Metric.mem_nhds_iff.mp ((hgc _ (hsub ht').2) (Ioi_mem_nhds hpos))
  have hnear := follow hr hd (fun t => hc.2 (hm t))
    (lt_min hd' (lt_min he' (lt_min ha hb))) r
  rw [h₀] at hnear
  filter_upwards [hnear] with z hz
  intro D hD hz'
  obtain ⟨f',_,_,h₀',_,hd₁,hm'⟩ := param hD hz' hz'
  have hh (t) (h : t ∈ Icc 0 r) := hz f' h₀' hd₁ (fun _ => hD.2 (hm' _)) t h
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
  obtain ⟨hvp,_,he⟩ := interior_subset (hgood _ hq)
  have hiq := he (hD.2 (hm' q)) hq'
  refine ⟨f' q,⟨hm' _,hiq⟩,hvp,fun heq => ?_⟩
  have hq₀ : 0 < q := (hsub (hJ hq)).1
  let E := f' '' Ico 0 q
  have hnon : X (f' 0) ≠ 0 := GlobalSections.periodic_nonzero hD.1 (fun _ _ => hr.contDiffAt) (hm' 0)
  have hE : SphereCycles.Orbit X E :=
    ⟨Dulac.periodicOrbit_of_closed hq₀ (heq.trans h₀'.symm) (fun t _ => hd₁ t) hnon,
      image_subset_iff.mpr fun _ _ => hD.2 (hm' _)⟩
  rw [hD.unique hE ⟨_,hm' 0,0,left_mem_Ico.mpr hq₀,rfl⟩ hreg]
  rintro _ ⟨v,hv,rfl⟩
  exact hd'' (Metric.mem_thickening_iff.mpr ⟨f v,hm _,(hdist _ ⟨hv.1,hv.2.le.trans (hj hq).2⟩).1⟩)

end Speissegger.AlgebraicSections
