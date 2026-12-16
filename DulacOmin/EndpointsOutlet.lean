module

public import DulacOmin.EndpointsModel
public import DulacOmin.EndpointsTransverse

@[expose] public section

/-!
# Separation of product levels on a transverse outlet

Near a given point of the sector, two nearby points of an ordered
leaf can be joined within any prescribed neighborhood. This uses
rectangles in the topological chart. Local transversality then
excludes two hits on the same positive product level.
-/

noncomputable section
open Set Filter Topology Dulac Dulac.Surface
namespace DulacOmin.Transport.Model.Sector

variable {X : Plane → Plane} {o p x y : Plane} (C : Sector X o) {U : Set Plane}

theorem compare_inside (hx : x ∈ C.inside) (hy : y ∈ C.inside) (he : C.label x = C.label y) :
    x = y ∨ Runs X C.region x y ∨ Runs X C.region y x := by
  have hp := (C.inside_pos hx).1
  have hq := (C.inside_pos hy).1
  rcases lt_trichotomy (C.coord x).1 (C.coord y).1 with h | h | h
  · exact .inr (.inl ((C.runs hx.1 hy.1).mpr (.inr ⟨hp,h,he⟩)))
  · have hk : C.coord x = C.coord y := by
      apply Prod.ext h
      apply mul_left_cancel₀ hp.ne'
      change (C.coord x).1 * (C.coord x).2 = (C.coord y).1 * (C.coord y).2 at he
      rwa [← h] at he
    exact .inl ((C.coord_spec hx.1).2.symm.trans ((congrArg C.chart hk).trans (C.coord_spec hy.1).2))
  exact .inr (.inr ((C.runs hy.1 hx.1).mpr (.inr ⟨hq,h,he.symm⟩)))

theorem local_runs (hp : p ∈ C.region) (hU : U ∈ 𝓝 p) :
    ∃ V ∈ 𝓝 p, ∀ x ∈ V, ∀ y ∈ V, Runs X C.region x y → Runs X U x y := by
  obtain ⟨hq,he⟩ := C.coord_spec hp
  obtain ⟨W,hw,hs⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (C.cont _ hq.1 (he.symm ▸ hU))
  obtain ⟨P,hP,Q,hQ,hpq⟩ := mem_nhds_prod_iff.mp hw
  obtain ⟨a,b,hab,hI⟩ := mem_nhds_iff_exists_Ioo_subset.mp hP
  obtain ⟨c,d,hcd,hJ⟩ := mem_nhds_iff_exists_Ioo_subset.mp hQ
  let D := Ioo a b ×ˢ Ioo c d
  have hD : D ∈ 𝓝 (C.coord p) := prod_mem_nhds (Ioo_mem_nhds hab.1 hab.2) (Ioo_mem_nhds hcd.1 hcd.2)
  obtain ⟨V,hv,hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (C.continuous_coord _ hp hD)
  refine ⟨V,hv,fun x hx y hy h => ?_⟩
  have h₁ : C.coord x ∈ D := hsub ⟨hx,h.start⟩
  have h₂ : C.coord y ∈ D := hsub ⟨hy,h.stop⟩
  obtain ⟨t,γ,hγ,hm⟩ := C.has_arc h
  refine ⟨t,γ,hγ.pos,hγ.start,hγ.finish,fun s ht => ⟨(hγ.run _ ht).1,?_⟩⟩
  have hl := C.order hγ hm (left_mem_Icc.mpr hγ.pos.le) ht ht.1
  have hr := C.order hγ hm ht (right_mem_Icc.mpr hγ.pos.le) ht.2
  rw [hγ.start] at hl
  rw [hγ.finish] at hr
  have h' : C.coord (γ s) ∈ D := ⟨⟨h₁.1.1.trans_le hl.1,hr.1.trans_lt h₂.1.2⟩,
    ⟨h₂.2.1.trans_le hr.2.1,hl.2.1.trans_lt h₁.2.2⟩⟩
  obtain ⟨h₃,h₄⟩ := C.coord_spec (hm ht)
  rw [← h₄]
  exact hs ⟨hpq ⟨hI h'.1,hJ h'.2⟩,h₃.1⟩

theorem outlet {j : ℝ → Plane} (hj : AnalyticAt ℝ j 0) (hp : j 0 ∈ C.region)
    (htr : det (X (j 0)) (deriv j 0) ≠ 0) :
    ∃ J ∈ 𝓝 (0:ℝ), InjOn j J ∧ InjOn (C.label ∘ j) (J ∩ j ⁻¹' C.inside) := by
  obtain ⟨U,hU,K,hK,hj',hn⟩ := transverse_local (C.analytic _ hp) hj htr
  obtain ⟨V,hV,hs⟩ := C.local_runs hp hU
  refine ⟨K ∩ j ⁻¹' V,Filter.inter_mem hK (hj.continuousAt hV),hj'.mono inter_subset_left,?_⟩
  rintro u ⟨⟨hu,h₁⟩,hx⟩ v ⟨⟨hv,h₂⟩,hy⟩ he
  rcases C.compare_inside hx hy he with h | h | h
  · exact hj' hu hv h
  · exact (hn _ hu _ hv (hs _ h₁ _ h₂ h)).elim
  exact (hn _ hv _ hu (hs _ h₂ _ h₁ h)).elim

end DulacOmin.Transport.Model.Sector
