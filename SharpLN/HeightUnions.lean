module

public import SharpLN.HeightRegularity

@[expose] public section

/-!
# Regularity tests of bounded multiplicity (§9.3)

To find ordered walls for arbitrarily many inputs one only
needs single and pairwise tests. The same applies after
labeling each input by membership in one further set.
-/

namespace SharpLN.Presentation

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

variable {X ι : Type*} [TopologicalSpace X] [Fintype ι] {x : X} {s : ι → X → Finset ℝ}

def heightUnion (s : ι → X → Finset ℝ) (x : X) : Finset ℝ :=
  Finset.univ.biUnion (fun i => s i x)

def pairHeights (s : ι → X → Finset ℝ) (i j : ι) (x : X) := s i x ∪ s j x

omit [TopologicalSpace X] in
@[simp] theorem mem_heightUnion {t : ℝ} : t ∈ heightUnion s x ↔ ∃ i, t ∈ s i x := by
  simp [heightUnion]

omit [TopologicalSpace X] in
theorem heightUnion_card {M : ℕ} (h : ∀ i, (s i x).card ≤ M) :
    (heightUnion s x).card ≤ Fintype.card ι * M := calc
  _ ≤ ∑ i, (s i x).card := Finset.card_biUnion_le
  _ ≤ ∑ _i : ι, M := Finset.sum_le_sum fun i _ => h i
  _ = _ := by simp

theorem heightUnion_bounded (h : ∀ i, locallyBoundedHeight (s i) x) :
    locallyBoundedHeight (heightUnion s) x := by
  choose a b hab using h
  obtain ⟨l,hl⟩ := (finite_range a).bddBelow
  obtain ⟨u,hu⟩ := (finite_range b).bddAbove
  refine ⟨l,u,?_⟩
  filter_upwards [eventually_all.mpr hab] with y hy t ht
  obtain ⟨i,hi⟩ := mem_heightUnion.mp ht
  exact ⟨(hl (mem_range_self i)).trans (hy i hi).1,(hy i hi).2.trans (hu (mem_range_self i))⟩

private theorem isolated {s : X → Finset ℝ} (h : RegularHeight s x) (t : ℝ) :
    ∃ V : Set ℝ, IsOpen V ∧ t ∈ V ∧ ∀ᶠ y in 𝓝 x, ((s y : Set ℝ) ∩ V).Subsingleton := by
  by_cases ht : t ∈ s x
  · obtain ⟨V,ho,hv,he⟩ := h.isolate t ht
    exact ⟨V,ho,hv,he.mono fun _ hh => not_not.mp hh⟩
  · obtain ⟨V,ho,hv,he⟩ := h.avoid t ht
    exact ⟨V,ho,hv,he.mono fun _ hh u hu => (hh ⟨u,hu⟩).elim⟩

/-- Each test involves at most two contributing families. -/
theorem heightUnion_regular (h : ∀ i j, RegularHeight (pairHeights s i j) x) :
    RegularHeight (heightUnion s) x := by
  have hs (i) : RegularHeight (s i) x := by
    have he : pairHeights s i i = s i := by funext y; simp [pairHeights]
    exact he ▸ h i i
  constructor
  · intro t ht
    choose V ho hv he using fun i => (hs i).avoid t (fun hi => ht (mem_heightUnion.mpr ⟨i,hi⟩))
    refine ⟨⋂ i, V i,isOpen_iInter_of_finite ho,mem_iInter.mpr hv,?_⟩
    filter_upwards [eventually_all.mpr he] with y hy hh
    obtain ⟨u,hu,hv'⟩ := hh
    obtain ⟨i,hi⟩ := mem_heightUnion.mp hu
    exact hy i ⟨u,hi,mem_iInter.mp hv' i⟩
  · intro t _
    choose V ho hv he using fun p : ι × ι => isolated (h p.1 p.2) t
    refine ⟨⋂ p, V p,isOpen_iInter_of_finite ho,mem_iInter.mpr hv,?_⟩
    filter_upwards [eventually_all.mpr he] with y hy hh
    apply hh
    intro u hu v hv'
    obtain ⟨i,hi⟩ := mem_heightUnion.mp hu.1
    obtain ⟨j,hj⟩ := mem_heightUnion.mp hv'.1
    exact hy (i,j) ⟨Finset.mem_union_left _ hi,mem_iInter.mp hu.2 (i,j)⟩
      ⟨Finset.mem_union_right _ hj,mem_iInter.mp hv'.2 (i,j)⟩
  · intro t ht V ho hv
    obtain ⟨i,hi⟩ := mem_heightUnion.mp ht
    filter_upwards [(hs i).persist t hi V ho hv] with y hy
    obtain ⟨u,hu,hv'⟩ := hy
    exact ⟨u,mem_heightUnion.mpr ⟨i,hu⟩,hv'⟩

/-- One-sided avoidance and persistence of a labeled subset,
combined with isolation of the ambient heights, suffice. -/
theorem labeledUnion_regular {Q : Set (X × ℝ)} (h : RegularHeight (heightUnion s) x)
    (hs : ∀ i, RegularHeight (labeled (s i) Q) x) :
    RegularHeight (labeled (heightUnion s) Q) x := by
  have hu (y) (t) : t ∈ labeled (heightUnion s) Q y ↔ ∃ i, t ∈ labeled (s i) Q y := by
    simp only [mem_labeled, mem_heightUnion, exists_and_right]
  constructor
  · intro t ht
    choose V ho hv he using fun i => (hs i).avoid t (fun hi => ht ((hu x t).mpr ⟨i,hi⟩))
    refine ⟨⋂ i, V i,isOpen_iInter_of_finite ho,mem_iInter.mpr hv,?_⟩
    filter_upwards [eventually_all.mpr he] with y hy hh
    obtain ⟨u,hu',hv'⟩ := hh
    obtain ⟨i,hi⟩ := (hu y u).mp hu'
    exact hy i ⟨u,hi,mem_iInter.mp hv' i⟩
  · intro t _
    obtain ⟨V,ho,hv,he⟩ := isolated h t
    refine ⟨V,ho,hv,?_⟩
    filter_upwards [he] with y hy hh
    exact hh (fun _ uh _ vh => hy ⟨(mem_labeled.mp uh.1).1,uh.2⟩
      ⟨(mem_labeled.mp vh.1).1,vh.2⟩)
  · intro t ht V ho hv
    obtain ⟨i,hi⟩ := (hu x t).mp ht
    filter_upwards [(hs i).persist t hi V ho hv] with y hy
    obtain ⟨u,hu',hv'⟩ := hy
    exact ⟨u,(hu y u).mpr ⟨i,hu'⟩,hv'⟩

end

end SharpLN.Presentation
