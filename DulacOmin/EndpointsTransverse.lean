module

public import DulacOmin.EndpointsRegular
public import DulacOmin.EndpointsEvent

@[expose] public section

/-! # An analytic transversal meets each local ordered leaf at most once -/

noncomputable section
open Set Filter Topology Dulac Dulac.Surface
namespace DulacOmin.Transport

theorem transverse_local {X : Plane → Plane} {j : ℝ → Plane}
    (ha : AnalyticAt ℝ X (j 0)) (hj : AnalyticAt ℝ j 0)
    (htr : det (X (j 0)) (deriv j 0) ≠ 0) :
    ∃ U ∈ 𝓝 (j 0), ∃ J ∈ 𝓝 (0:ℝ), InjOn j J ∧
      ∀ u ∈ J, ∀ v ∈ J, ¬ Runs X U (j u) (j v) := by
  have hn : X (j 0) ≠ 0 := by intro h; simp [h,det] at htr
  obtain ⟨A⟩ := window_at_point (T := ∅) ha
  let F := fun w : Plane => A.flow (j w.1,w.2)
  have hf : AnalyticAt ℝ F (0,0) :=
    (A.analytic (j 0,0) ⟨A.base,le_rfl,A.more.le⟩).comp_of_eq
      ((hj.comp_of_eq analyticAt_fst rfl).prod analyticAt_snd) rfl
  have hd : HasDerivAt (fun z => F (0,z)) (X (j 0)) 0 := by
    simpa only [F,A.start _ A.base] using (A.run _ A.base _ (left_mem_Icc.mpr A.more.le)).1
  obtain ⟨g,_,_,_,hg⟩ := transverse_event hf hj (A.start _ A.base) hd htr
  obtain ⟨P,hP,Q,hQ,hpq⟩ := mem_nhds_prod_iff.mp hg
  obtain ⟨V,hV,S,hS,hvs⟩ := mem_nhds_prod_iff.mp hQ
  obtain ⟨d,hd,hs⟩ := Metric.mem_nhds_iff.mp hV
  obtain ⟨b,hb,W,hW,he⟩ := A.escapes_before hn hd
  let U := W ∩ {z | AnalyticAt ℝ X z}
  let J := P ∩ S ∩ j ⁻¹' A.U
  have hU : U ∈ 𝓝 (j 0) := Filter.inter_mem hW ha.eventually_analyticAt
  have hJ : J ∈ 𝓝 (0:ℝ) := Filter.inter_mem (Filter.inter_mem hP hS) (hj.continuousAt (A.isOpen.mem_nhds A.base))
  have hunique (u v t) (hu : u ∈ J) (hv : v ∈ J) (ht : t ∈ V)
      (hval : A.flow (j u,t) = j v) : (t,v) = ((0:ℝ),u) := by
    have h₁ := hpq (show (u,t,v) ∈ P ×ˢ Q from ⟨hu.1.1,hvs ⟨ht,hv.1.2⟩⟩)
    have h₂ := hpq (show (u,(0:ℝ),u) ∈ P ×ˢ Q from ⟨hu.1.1,hvs ⟨mem_of_mem_nhds hV,hu.1.2⟩⟩)
    exact (h₁.mp hval).symm.trans (h₂.mp (A.start _ hu.2))
  refine ⟨U,hU,J,hJ,?_,?_⟩
  · intro u hu v hv h
    exact (congrArg Prod.snd (hunique u v 0 hu hv (mem_of_mem_nhds hV) ((A.start _ hu.2).trans h))).symm
  rintro u hu v hv ⟨t,γ,ht,h₀,h₁,hγ⟩
  have hrun (s) (hs : s ∈ Icc 0 t) : SolutionAt X γ s := ⟨(hγ _ hs).1,(hγ _ hs).2.2⟩
  have hbase : γ 0 ∈ A.U := h₀.symm ▸ hu.2
  have hb' := hb.2.trans_le (min_le_left _ _)
  have hshort : t < b := by
    by_contra! hle
    have heq := A.agree hbase (fun _ h => hrun _ (Icc_subset_Icc_right hle h)) hb'.le
      (right_mem_Icc.mpr hb.1.le)
    exact he _ (hγ 0 (left_mem_Icc.mpr ht.le)).2.1 (heq ▸ (hγ _ ⟨hb.1.le,hle⟩).2.1)
  have heq := A.agree hbase hrun (hshort.trans hb').le (right_mem_Icc.mpr ht.le)
  rw [h₀,h₁] at heq
  have hv' : t ∈ V := hs (mem_ball_zero_iff.mpr (by
    rw [Real.norm_eq_abs,abs_of_pos ht]; exact hshort.trans (hb.2.trans_le (min_le_right _ _))))
  exact ht.ne' (congrArg Prod.fst (hunique u v t hu hv hv' heq.symm))

end DulacOmin.Transport
