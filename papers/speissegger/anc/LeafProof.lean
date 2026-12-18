module
public import LeafSphere
public import LeafMaximal
public import Speissegger.AnswerLeaves

/-! # The maximal-leaf test, including the default, agrees with geometric progression -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Speissegger.Leaf
open Question
set_option autoImplicit false

variable {X : Space → Space} {H W : Set Space} {C : Set (Set Space)} {x y : Space}
  {I : Set ℝ} {γ : ℝ → Space}

lemma RegularRun.ori (h : RegularRun X H I γ) : oriented X H I γ :=
  ⟨fun _ => 1,continuousOn_const,fun t ht => ⟨zero_lt_one,by simpa using (h t ht).1,(h t ht).2⟩⟩

theorem maximal_next (hX : AnalyticField X) (hC : Sections W C)
    (hcell : ∀ H ∈ C, Cell X H) (h : nextMaximal X W C x y) : next X W C x y := by
  obtain ⟨hx,hy,hxy,hx',hy',H,hH,a,b,γ,hi,hg,hm,hl,hr⟩ := h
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
  refine ⟨hx,hy,hxy,H,hH,hC.2.1 hx,hC.2.1 hy,hx',hy',a,b,γ,hi,?_,hp,hq⟩
  intro t ht
  obtain ⟨h₁,h₂,h₃⟩ := hg t ht
  exact ⟨h₁,h₂,h₃,hs h₃⟩

theorem finite_next (ha : AnalyticField X) : next X W C x y ↔ Plain.Next X W C x y := by
  constructor
  · rintro ⟨hx,hy,hxy,H,hH,h⟩
    change Sphere.Passage X H x y at h
    obtain ⟨Y,he,hY⟩ := ha.intrinsic.extension
    have hw := (h.congr he).travel (hY _ h.1).continuousAt (hY _ h.2.1).continuousAt
    obtain ⟨t,γ,hγ,h₀,h₁⟩ := (hw.first.agree he.symm).travel
    exact ⟨hx,hy,hxy,H,hH,t,hγ.lt,γ,h₀,h₁,
      fun u hu => ⟨hγ.surface hu,hγ.regular u hu,hγ.deriv u hu⟩,hγ.inside⟩
  rintro ⟨hx,hy,hxy,H,hH,T,hT,γ,hi,hf,hγ,hu⟩
  have hw : Sphere.Travel X H x y :=
    ⟨T,γ,⟨hT,fun t ht => (hγ t ht).2.2,fun t ht => (hγ t ht).2.1,hu,
      fun t ht => (hγ t ht).1⟩,hi,hf⟩
  exact ⟨hx,hy,hxy,H,hH,hw.passage⟩

theorem identification : Identification := by
  intro X W C ha hs hc
  have eq (x y) : nextMaximal X W C x y ↔ next X W C x y :=
    ⟨maximal_next ha hs hc,of_passage hs⟩
  refine ⟨eq,?_,fun x y => (eq x y).trans (finite_next ha)⟩
  ext z
  simp only [maximalGraph,forwardGraph,mem_ofPred_eq,eq]

theorem verified : Claims := ⟨graph_ends,identification⟩

end Speissegger.Leaf
