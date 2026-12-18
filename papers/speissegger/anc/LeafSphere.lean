module
public import LeafScalar
public import Speissegger.Answer.Signs
public import Speissegger.Answer.Orientation
public import Speissegger.Answer.ClockImage

/-! # Embedding and two limiting points in a chart of the sphere -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
namespace Speissegger.Leaf
open Question
set_option autoImplicit false

variable {I : Set ℝ} {γ : ℝ → Space} {n : Space} {l : Filter ℝ}

theorem chart_end (hn : n ∈ sphere) (he : Endpoint I l) (hi : I.OrdConnected)
    (hvis : MapsTo γ I (Sphere.visible n))
    (hm : OneSided I l (fun t => (intoChart n (γ t)).1))
    (hj : InjOn (fun t => (intoChart n (γ t)).1) I)
    (hx : ContinuousOn (fun t => (intoChart n (γ t)).1) I)
    {Q : Plane → ℝ} (hQ : AnalyticOnNhd ℝ Q univ) {s : ℝ → ℝ}
    (hs : ∀ t ∈ I, 0 < s t)
    (hd : ∀ t ∈ I, HasDerivAt (fun t => (intoChart n (γ t)).2)
      (s t * Q (intoChart n (γ t))) t) : ∃ p, Tendsto γ l (𝓝 p) := by
  by_cases h : ∃ p ∈ Sphere.visible n, MapClusterPt p l γ
  · obtain ⟨p,hp,h⟩ := h
    have hread : ContinuousAt (intoChart n) p := Sphere.read_continuousAt hn hp
    have hcx := h.continuousAt_comp hread.fst
    have hcy := h.continuousAt_comp hread.snd
    have h₁ := hm.limit he.inside hcx
    have h₂ := ordinate_limit (y := fun t => (intoChart n (γ t)).2) he hi hx hj h₁ hQ hd hs hcy
    have hh : Tendsto (fun t => intoChart n (γ t)) l (𝓝 (intoChart n p)) := h₁.prodMk_nhds h₂
    refine ⟨_,((Sphere.analytic_paint n _).continuousAt.tendsto.comp hh).congr' ?_⟩
    exact eventually_of_mem he.inside fun t ht => Sphere.paint_read hn (hvis ht)
  refine ⟨pole n,Sphere.globe_compact.tendsto_nhds_of_unique_mapClusterPt
    (eventually_of_mem he.inside fun t ht => (hvis ht).1) ?_⟩
  intro p hp hv
  by_contra h'
  exact h ⟨p,⟨hp,h'⟩,hv⟩

lemma weak {x : ℝ → ℝ} (h : StrictMonoOn x I ∨ StrictAntiOn x I) :
    MonotoneOn x I ∨ AntitoneOn x I :=
  h.imp (fun h => h.monotoneOn) (fun h => h.antitoneOn)

theorem graph_ends : GraphEnds := by
  intro X hX a b γ I hi ho hgraph
  obtain ⟨s,hcs,h⟩ := ho
  obtain ⟨n,hn,hpole,hgraph⟩ := hgraph
  have hvis : MapsTo γ I (Sphere.visible n) :=
    fun t ht => ⟨(h t ht).2.2.2,hpole _ ht⟩
  have hs (t) (ht : t ∈ I) := (h t ht).1
  have hc : ContinuousOn γ I := fun t ht => (h t ht).2.1.continuousAt.continuousWithinAt
  have hread : ContinuousOn (intoChart n) (γ '' I) := by
    rintro p ⟨t,ht,rfl⟩
    exact (Sphere.read_continuousAt hn (hvis ht)).continuousWithinAt
  let u := fun t => intoChart n (γ t)
  let V := chartVelocity n X
  have ha : AnalyticOnNhd ℝ V univ := hX.ambient.chart n hn
  have hdu (t) (ht : t ∈ I) : HasDerivAt u (s t • V (u t)) t := by
    have hd := ((Sphere.analytic_read hn (hvis ht)).differentiableAt.hasFDerivAt).comp_hasDerivAt t
      (h t ht).2.1
    apply hd.congr_deriv
    unfold V
    rw [map_smul,chartVelocity,show fromChart n (u t) = γ t from Sphere.paint_read hn (hvis ht)]
    rfl
  have hu : ContinuousOn u I := fun t ht => (hdu t ht).continuousAt.continuousWithinAt
  have hV : ContinuousOn (fun t => V (u t)) I := ha.continuousOn.comp hu (mapsTo_univ u I)
  have hnz (t) (ht : t ∈ I) : V (u t) ≠ 0 := by
    intro hz
    have hback := Sphere.paint_apply hX.intrinsic.1 hn (u t)
    have he : Sphere.paint n (u t) = γ t := Sphere.paint_read hn (hvis ht)
    rw [← chartVelocity_eq hn,show chartVelocity n X (u t) = 0 from hz,map_zero,he] at hback
    exact (h t ht).2.2.1 hback.symm
  have hdx (t) (ht : t ∈ I) :
      HasDerivAt (fun v => (u v).1) (s t * (V (u t)).1) t := by
    simpa using (hdu t ht).hasFDerivAt.fst.hasDerivAt
  have hdy (t) (ht : t ∈ I) :
      HasDerivAt (fun v => (u v).2) (s t * (V (u t)).2) t := by
    simpa using (hdu t ht).hasFDerivAt.snd.hasDerivAt
  have hn' (t) (ht : t ∈ I) : s t * (V (u t)).1 ≠ 0 ∨ s t * (V (u t)).2 ≠ 0 := by
    by_cases hz : (V (u t)).1 = 0
    · right
      exact mul_ne_zero (hs _ ht).ne' (fun he => hnz _ ht (Prod.ext hz he))
    exact .inl (mul_ne_zero (hs _ ht).ne' hz)
  have hI := times_ordered a b
  have hm := graph_direction hI (times_open a b) (hcs.mul hV.fst) (hcs.mul hV.snd)
    hdx hdy hn' hgraph
  have both : IsEmbedding (I.domRestrict γ) ∧
      (∃ p, Tendsto γ (leftEnd a) (𝓝 p)) ∧ (∃ q, Tendsto γ (rightEnd b) (𝓝 q)) := by
    rcases hm with ⟨hx,hy⟩ | hx
    · have hl := one_sided_both (.inl hx)
      have hr := one_sided_both (weak hy)
      exact ⟨projected_embedding hI hc hread.snd hy,
        spherical_limit hn (left_times hi) hvis hl.1 hr.1,
        spherical_limit hn (right_times hi) hvis hl.2 hr.2⟩
    have hl := one_sided_both (weak hx)
    have hj := hx.elim (fun h => h.injOn) (fun h => h.injOn)
    have hq : AnalyticOnNhd ℝ (fun z => (V z).2) univ := 
      fun z h => analyticAt_snd.comp (ha z h)
    exact ⟨projected_embedding hI hc hread.fst hx,
      chart_end hn (left_endpoint hi) hI hvis hl.1 hj hu.fst hq hs hdy,
      chart_end hn (right_endpoint hi) hI hvis hl.2 hj hu.fst hq hs hdy⟩
  obtain ⟨hg,⟨p,hp⟩,q,hq⟩ := both
  refine ⟨hg,p,q,hp,hq,Subset.antisymm (external_subset hi hc hp hq) ?_⟩
  exact insert_subset ((left_endpoint hi).exterior hg hp.mapClusterPt)
    (singleton_subset_iff.mpr ((right_endpoint hi).exterior hg hq.mapClusterPt))

end Speissegger.Leaf
