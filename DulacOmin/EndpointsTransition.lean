module

public import DulacOmin.EndpointsPairing
public import DulacOmin.EndpointsLanguage

@[expose] public section

/-!
# The first-hit graph of a saddle sector

The transition and its convergence are constructed from the oriented
orbital equivalence and section data. The sector itself is allowed
to be nondefinable. The graph is that of an actual first hit in the
punctured sector.
-/

noncomputable section
open Set Filter Topology Dulac Hilbert16.Interior.Bridge
namespace DulacOmin.Transport.Model.Sector

variable {T : Set Atom} {X : Plane → Plane} {o : Plane} {i j : ℝ → Plane} {C : Sector X o}

def Realizes (C : Sector X o) (i j : ℝ → Plane) (f : ℝ → ℝ) (d e : ℝ) : Prop :=
  0 < d ∧ 0 < e ∧ ∀ δ ∈ Ioc 0 d,
    sectionGraph X C.region (Ioo 0 δ) (Ioo 0 e) i j = graphOn (Ioo 0 δ) f

theorem Gates.transition (h : C.Gates i j) :
    ∃ f : ℝ → ℝ, Tendsto f (𝓝[>] 0) (𝓝[>] 0) ∧ SectorGerm X o i j f ∧
      ∃ d e, C.Realizes i j f d e := by
  obtain ⟨J,hJ,hj,hc,f,hf,he⟩ := h.matches
  have hpass : ∀ᶠ u in 𝓝[>] (0:ℝ), ∃ t γ, Arc X (i u) (j (f u)) t γ ∧
      (∀ s ∈ Ioo 0 t, γ s ∉ j '' J) ∧ MapsTo γ (Icc 0 t) C.region := by
    filter_upwards [he] with u h
    obtain ⟨hv,hx,hy,hr⟩ := h
    obtain ⟨t,γ,hγ,hm⟩ := C.has_arc ((C.runs hx.1 hy.1).mpr hr)
    refine ⟨t,γ,hγ,?_,hm⟩
    rintro s hs ⟨v,hv',he'⟩
    have hr := C.before hγ hm (Ioo_subset_Icc_self hs) (right_mem_Icc.mpr hγ.pos.le) hs.2
    rw [← he',hγ.finish] at hr
    have hl : C.label (j v) = C.label (j (f u)) := (hr.ordered (C.coord_spec hy.1).1).2.2
    have hn : j v ∈ C.inside := ⟨he'.symm ▸ hm (Ioo_subset_Icc_self hs),hl.symm ▸ hy.2⟩
    exact hr.ne (congrArg (C.coord ∘ j) (hc ⟨hv',hn⟩ ⟨hv,hy⟩ hl))
  have hsector : SectorGerm X o i j f := by
    refine ⟨C.chart,C.cont,C.inj,C.center,J,hJ,hj,?_⟩
    filter_upwards [hpass] with u hu
    obtain ⟨t,γ,hγ,hno,hm⟩ := hu
    exact ⟨t,γ,hγ,hno,C.orderedArc hγ hm⟩
  obtain ⟨e,he,hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (nhdsWithin_le_nhds hJ)
  have hhit : ∀ᶠ u in 𝓝[>] (0:ℝ), f u ∈ Ioo 0 e ∧
      (i u,j (f u)) ∈ firstHit X C.region (j '' Ioo 0 e) := by
    filter_upwards [hpass,hf (Ioo_mem_nhdsGT he)] with u hu hv
    obtain ⟨t,γ,hγ,hno,hm⟩ := hu
    exact ⟨hv,mem_image_of_mem j hv,t,γ,hγ.pos,hγ.start,hγ.finish,
      fun _ hs => ⟨(hγ.run _ hs).1,hm hs⟩,fun _ hs he => hno _ hs (image_mono hsub he)⟩
  obtain ⟨d,hd,hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hhit
  refine ⟨f,hf,hsector,d,e,hd,he,fun δ hδ => ?_⟩
  ext ⟨u,v⟩
  constructor
  · rintro ⟨⟨hu,hv⟩,hh⟩
    obtain ⟨hu',hf'⟩ := hs (Ioo_subset_Ioo_right hδ.2 hu)
    exact ⟨hu,hj (hsub hu') (hsub hv) (firstHit_unique C.analytic hf' hh)⟩
  rintro ⟨hu,hv⟩
  change f u = v at hv
  subst v
  obtain ⟨hu',hf'⟩ := hs (Ioo_subset_Ioo_right hδ.2 hu)
  exact ⟨⟨hu,hu'⟩,hf'⟩

theorem Gates.elementary (h : C.Gates i j) (hX : SaddleOrNode X o) :
    ∃ f ∈ Named.elementaryGerms, Tendsto f (𝓝[>] 0) (𝓝[>] 0) ∧ ∃ d e, C.Realizes i j f d e := by
  obtain ⟨f,hf,hs,hr⟩ := h.transition
  exact ⟨f,⟨X,o,i,j,hX,h.inAnalytic,h.outAnalytic,hf.mono_right nhdsWithin_le_nhds,h.approaching,hs⟩,
    hf,hr⟩

theorem Gates.definable (h : C.Gates i j) (hX : AnalyticAt ℝ X o) (hi : IndividualPassage T X o) :
    ∃ d e f, C.Realizes i j f d e ∧ Tendsto f (𝓝[>] 0) (𝓝[>] 0) ∧ DefMap T (Ioo 0 d) f := by
  obtain ⟨f,hf,hsec,d,e,hd,he,hr⟩ := h.transition
  obtain ⟨δ,hδ,hg⟩ := sector_definable hi hX h.inAnalytic h.outAnalytic
    (hf.mono_right nhdsWithin_le_nhds) h.approaching hsec
  exact ⟨min δ d,e,f,⟨lt_min hδ hd,he,fun z hz => hr z ⟨hz.1,hz.2.trans (min_le_right _ _)⟩⟩,
    hf,hg.restrict (open_interval _ _) (Ioo_subset_Ioo_right (min_le_left _ _))⟩

/-- In either first-order language the physical section graph is a
binary predicate, even when the sector itself is not definable. -/
theorem Gates.named (h : C.Gates i j) (hX : SaddleOrNode X o)
    {D : Set (ℝ → ℝ)} (hD : Named.elementaryGerms ⊆ D) (d : D → ℝ) (hd : ∀ f, 0 < d f)
    (extended : Bool) (P : Named.Predicates) :
    ∃ a > 0, ∃ b > 0, ∃ R : (Named.language D d extended P).Relations 2,
      ∀ w : Fin 2 → ℝ, FirstOrder.Language.Structure.RelMap R w ↔
        (w 0,w 1) ∈ sectionGraph X C.region (Ioo 0 a) (Ioo 0 b) i j := by
  obtain ⟨f,hf,_,r,b,hr,hb,he⟩ := h.elementary hX
  let g : D := ⟨f,hD hf⟩
  let a := min r (d g/2)
  have ha : 0 < a := lt_min hr (half_pos (hd g))
  let S : Named.Representative D d :=
    ⟨g,a,ha,.inl ((min_le_right _ _).trans_lt (half_lt_self (hd g))),
      Ioo 0 a,Subset.rfl,Ioo_subset_Icc_self⟩
  refine ⟨a,ha,b,hb,Named.Relations.transition S,fun w => ?_⟩
  rw [he _ ⟨ha,min_le_left _ _⟩]
  change (w 0 ∈ Ioo 0 a ∧ S.value (w 0) = w 1) ↔ (w 0 ∈ Ioo 0 a ∧ f (w 0) = w 1)
  exact and_congr_right fun hw => by simp [Named.Representative.value,S,g,hw.1.ne']

end DulacOmin.Transport.Model.Sector
