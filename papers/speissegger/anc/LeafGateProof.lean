module
public import LeafProof
public import LeafGateLocal
public import LeafGateJoin
public import Speissegger.Correspondence.Infinity

/-! # The outgoing regular endpoint belongs to the gate set -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Speissegger.LeafGate
open Question Leaf
set_option autoImplicit false

variable {X : Space → Space} {H W : Set Space} {C : Set (Set Space)}
  {x y : Space} {a b : Option ℝ} {γ : ℝ → Space}

theorem outgoing (hX : AnalyticField X) (hC : Sections W C)
    (hcov : Coverage X W C) (hH : H ∈ C) (hi : (times a b).Nonempty)
    (hg : RegularRun X H (times a b) γ) (hm : Maximal X H (times a b) γ)
    (hq : Tendsto γ (rightEnd b) (𝓝 y)) (hy : X y ≠ 0) : y ∈ W := by
  obtain ⟨_,Y,he,hY⟩ := hX.ambient
  have hs := (hC.2.2.2.1 H hH).1
  have hz (u) (hu : u ∈ times a b) : γ u ∈ sphere := hs (hg u hu).2.2
  have hy' : y ∈ sphere := Sphere.globe_compact.isClosed.mem_of_tendsto hq
    (eventually_of_mem (right_times hi) hz)
  cases b with
  | none =>
    have hd : ∀ᶠ u in atTop, HasDerivAt γ (Y (γ u)) u :=
      eventually_of_mem (right_times hi) (fun u hu => (hg u hu).1.congr_deriv (he (hz u hu)))
    exact (hy ((he hy').trans (Speissegger.Endpoint.at_top hd (hY _ hy').continuousAt hq))).elim
  | some t =>
    by_contra hn
    obtain ⟨D,hD,hd⟩ := hcov.2 y hy' hy hn
    have hs' := (hC.2.2.2.1 D hD).1
    have hu : Through X D y := by
      rcases hd with hd | ⟨η,hη,hmid⟩
      · exact open_through hX hy' hy hd
      · exact tangent_through (hη.oriented hX hs') hmid
    obtain ⟨η,hη,hh⟩ := hu t
    exact no_extension hY he hs hs' (hcov.1 H hH D hD) hi hg hm hy' hq hη hh

theorem end_maximal (hX : AnalyticField X) (hC : Sections W C)
    (hcell : ∀ H ∈ C, Cell X H) (hcov : Coverage X W C) :
    nextEnd X W C x y ↔ nextMaximal X W C x y := by
  refine ⟨?_,fun h => ⟨h.1,h.2.2⟩⟩
  rintro ⟨hx,hxy,hx',hy',H,hH,a,b,γ,hi,hg,hm,hl,hr⟩
  have hs := (hC.2.2.2.1 H hH).1
  have ht : ∃ p q, Tendsto γ (leftEnd a) (𝓝 p) ∧ Tendsto γ (rightEnd b) (𝓝 q) ∧
      external (γ '' times a b) ⊆ {p,q} := by
    rcases hcell H hH with hsg | hprop
    · exact hg.ori.limits hi hs hsg
    rcases hprop a b γ hi hg hm with hgraph | ⟨hge,hf⟩
    · have ho : RegularRun X sphere (times a b) γ :=
        fun t h => ⟨(hg t h).1,(hg t h).2.1,hs (hg t h).2.2⟩
      obtain ⟨_,p,q,hp,hq,he⟩ := graph_ends X hX a b γ hi ho.ori hgraph
      exact ⟨p,q,hp,hq,he.subset⟩
    have him : γ '' times a b ⊆ sphere := by
      rintro _ ⟨t,ht,rfl⟩
      exact hs (hg _ ht).2.2
    have hk : IsCompact (closure (γ '' times a b)) :=
      Sphere.globe_compact.of_isClosed_subset isClosed_closure
        (closure_minimal him Sphere.globe_compact.isClosed)
    obtain ⟨p,q,hp,hq,he⟩ := leaf_property a b γ hi hge hk hf
    exact ⟨p,q,hp,hq,he.subset⟩
  obtain ⟨p,q,hp,hq,he⟩ := ht
  have hxp : x = p := eq_of_nhds_neBot (hl.clusterPt.mono hp).neBot
  obtain eq | eq := mem_insert_iff.mp (he hr)
  · exact (hxy (hxp.trans eq.symm)).elim
  have hyq : y = q := eq
  rw [← hxp] at hp
  rw [← hyq] at hq
  have hy := outgoing hX hC hcov hH hi hg hm hq hy'
  exact ⟨hx,hy,hxy,hx',hy',H,hH,a,b,γ,hi,hg,hm,hl,hr⟩

theorem verified : Claims := by
  intro X W C ha hs hc hcov
  have he := identification X W C ha hs hc
  have eq (x y) : nextEnd X W C x y ↔ nextMaximal X W C x y :=
    end_maximal ha hs hc hcov
  refine ⟨fun x y => (eq x y).trans (he.2.2 x y),?_⟩
  rw [← he.2.1]
  ext z
  simp only [endGraph,maximalGraph,mem_ofPred_eq,eq]

end Speissegger.LeafGate
