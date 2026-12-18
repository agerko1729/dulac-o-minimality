module
public import LeafQuestion
public import Speissegger.Answer.TimeEnds

/-! # A trajectory cannot continue inside the cell past a gate point -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Speissegger.Leaf
open Question
set_option autoImplicit false

variable {X : Space → Space} {a b : Option ℝ} {γ : ℝ → Space}
  {H W : Set Space} {C : Set (Set Space)} {p q : Space}

theorem maximal_at_gates (hi : (times a b).Nonempty)
    (hp : Tendsto γ (leftEnd a) (𝓝 p)) (hq : Tendsto γ (rightEnd b) (𝓝 q))
    (hp' : p ∉ H) (hq' : q ∉ H) : Maximal X H (times a b) γ := by
  intro J η _ hj hs he hr t ht
  obtain ⟨u,hu⟩ := hi
  constructor
  · cases a with
    | none => exact mem_univ t
    | some a =>
      change a < t
      by_contra! hn
      have ha : a ∈ J := hj.out ht (hs hu) ⟨hn,(show a < u from hu.1).le⟩
      have he' : γ =ᶠ[leftEnd (some a)] η :=
        eventually_of_mem (left_times ⟨u,hu⟩) he
      have ht' : Tendsto η (leftEnd (some a)) (𝓝 (η a)) :=
        (hr _ ha).1.continuousAt.continuousWithinAt
      have eq := tendsto_nhds_unique (hp.congr' he') ht'
      exact hp' (eq.symm ▸ (hr _ ha).2.2)
  cases b with
  | none => exact mem_univ t
  | some b =>
    change t < b
    by_contra! hn
    have hb : b ∈ J := hj.out (hs hu) ht ⟨(show u < b from hu.2).le,hn⟩
    have he' : γ =ᶠ[rightEnd (some b)] η :=
      eventually_of_mem (right_times ⟨u,hu⟩) he
    have ht' : Tendsto η (rightEnd (some b)) (𝓝 (η b)) :=
      (hr _ hb).1.continuousAt.continuousWithinAt
    have eq := tendsto_nhds_unique (hq.congr' he') ht'
    exact hq' (eq.symm ▸ (hr _ hb).2.2)

theorem of_passage (hc : Sections W C) (h : next X W C p q) : nextMaximal X W C p q := by
  obtain ⟨hw,hw',hpq,H,hH,_,_,hp,hq,a,b,γ,hi,hγ,h₁,h₂⟩ := h
  have hm := hc.2.2.2.2 H hH
  have hn := disjoint_left.mp hm hw
  have hn' := disjoint_left.mp hm hw'
  have hr : RegularRun X H (times a b) γ :=
    fun t ht => ⟨(hγ t ht).1,(hγ t ht).2.1,(hγ t ht).2.2.1⟩
  change Tendsto γ (leftEnd a) (𝓝 p) at h₁
  change Tendsto γ (rightEnd b) (𝓝 q) at h₂
  refine ⟨hw,hw',hpq,hp,hq,H,hH,a,b,γ,hi,hr,maximal_at_gates hi h₁ h₂ hn hn',
    h₁.mapClusterPt,?_,?_⟩
  · exact h₂.mapClusterPt.clusterPt.mem_closure_of_mem _ (image_mem_map (right_times hi))
  rintro ⟨t,ht,he⟩
  exact hn' (he ▸ (hr t ht).2.2)

end Speissegger.Leaf
