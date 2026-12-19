module

public import SharpLN.BoundaryLimits
public import SharpLN.CellCharts
public import SharpLN.VerticalLabels

@[expose] public section

/-!
# Persistence of isolated heights under compact limits (§8.1)

At a finite limiting fiber, choose a strip whose two
edges miss the fiber. On a sufficiently small closed
ball in the base the approximating relations miss both
edges as well. Their restricted projections are closed
by compactness and relatively open by local persistence.
No global choice of approximating sheets is needed.
-/

namespace SharpLN.Presentation

open LN Set TopologicalSpace Metric Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

variable {n : ℕ} {K : Compact (n+1)} {Z : Compact n}

def stripBase (K : Compact (n+1)) (V : Set ℝ) :=
  Fin.init '' ((K : Set (RealSpace (n+1))) ∩ (fun z => z (Fin.last n)) ⁻¹' V)

theorem stripBase_closed {V : Set ℝ} (h : IsClosed V) : IsClosed (stripBase K V) :=
  ((K.isCompact.inter_right (h.preimage (continuous_apply _))).image CellChart.init_cont).isClosed

theorem stripBase_iff (K : Compact (n+1)) (V : Set ℝ) (x : RealSpace n) :
    x ∈ stripBase K V ↔ (fiber (K : Set (RealSpace (n+1))) x ∩ V).Nonempty := by
  constructor
  · rintro ⟨z,⟨hz,hv⟩,rfl⟩
    exact ⟨z (Fin.last n),by simpa [fiber] using hz,hv⟩
  · rintro ⟨t,ht,hv⟩
    exact ⟨Fin.snoc x t,⟨ht,by simpa using hv⟩,Fin.init_snoc _ _⟩

/-- Local openness of the base projection at every retained
height away from the compact exceptional set. -/
def Persistent (K : Compact (n+1)) (Z : Compact n) : Prop :=
  ∀ V : Set ℝ, IsOpen V → stripBase K V \ (Z : Set (RealSpace n)) ⊆ interior (stripBase K V)

private theorem strip_full (h : Persistent K Z) {a b : ℝ} {C : Set (RealSpace n)}
    (hc : IsPreconnected C) (hz : Disjoint C (Z : Set (RealSpace n)))
    (he : Disjoint C (stripBase K {a,b})) (ht : (C ∩ stripBase K (Ioo a b)).Nonempty) :
    C ⊆ stripBase K (Icc a b) := by
  let W := stripBase K (Icc a b)
  let U := interior (stripBase K (Ioo a b))
  have hs : U ⊆ W := by
    intro x hx
    obtain ⟨t,hm,hl,hu⟩ := (stripBase_iff _ _ _).mp (interior_subset hx)
    exact (stripBase_iff _ _ _).mpr ⟨t,hm,hl.le,hu.le⟩
  have hf {x} (hx : x ∈ C) (hm : x ∈ stripBase K (Ioo a b)) : x ∈ U :=
    h _ isOpen_Ioo ⟨hm,Set.disjoint_left.mp hz hx⟩
  have hcov : C ⊆ U ∪ Wᶜ := by
    intro x hx
    by_cases hm : x ∈ W
    · left
      obtain ⟨t,hm,hl,hu⟩ := (stripBase_iff _ _ _).mp hm
      have hn : t ∉ ({a,b} : Set ℝ) := fun hh =>
        Set.disjoint_left.mp he hx ((stripBase_iff _ _ _).mpr ⟨t,hm,hh⟩)
      rcases hl.lt_or_eq with hl | rfl
      · rcases hu.lt_or_eq with hu | rfl
        · exact hf hx ((stripBase_iff _ _ _).mpr ⟨t,hm,hl,hu⟩)
        · exact (hn (by simp)).elim
      · exact (hn (by simp)).elim
    · exact .inr hm
  obtain ⟨x,hx,hm⟩ := ht
  intro y hy
  by_contra hn
  obtain ⟨v,_,hv,hv'⟩ := hc U Wᶜ isOpen_interior (stripBase_closed isClosed_Icc).isOpen_compl
    hcov ⟨x,hx,hf hx hm⟩ ⟨y,hy,hn⟩
  exact hv' (hs hv)

variable {I : Type*} {l : Filter I} [l.NeBot] {p : I → Compact (n+1)} {q : I → Compact n}

omit [l.NeBot] in
private theorem miss_strip (hp : Tendsto p l (𝓝 K)) {U : Set (RealSpace n)} {V : Set ℝ}
    (hu : IsClosed U) (hv : IsClosed V) (he : Disjoint U (stripBase K V)) :
    ∀ᶠ i in l, Disjoint U (stripBase (p i) V) := by
  let T : Set (RealSpace (n+1)) := Fin.init ⁻¹' U ∩ (fun z => z (Fin.last n)) ⁻¹' V
  have hc : IsClosed T := (hu.preimage CellChart.init_cont).inter (hv.preimage (continuous_apply _))
  have hs : (K : Set (RealSpace (n+1))) ⊆ Tᶜ :=
    fun z hz hh => Set.disjoint_left.mp he hh.1 ⟨z,⟨hz,hh.2⟩,rfl⟩
  filter_upwards [hp.eventually ((Compacts.isOpen_subsets_of_isOpen hc.isOpen_compl).mem_nhds hs)]
    with i hi
  refine Set.disjoint_left.mpr fun x hx hh => ?_
  obtain ⟨z,⟨hz,ht⟩,rfl⟩ := hh
  exact hi hz ⟨hx,ht⟩

theorem persistent_limit_strip (hp : Tendsto p l (𝓝 K)) (hq : Tendsto q l (𝓝 Z))
    (h : ∀ᶠ i in l, Persistent (p i) (q i)) {a b : ℝ} {x : RealSpace n}
    (hx : x ∉ Z) (ht : x ∈ stripBase K (Ioo a b)) (he : x ∉ stripBase K {a,b}) :
    x ∈ interior (stripBase K (Icc a b)) := by
  have hc : IsClosed ({a,b} : Set ℝ) := (Set.toFinite _).isClosed
  have ho := ((stripBase_closed (K := K) hc).union Z.isCompact.isClosed).isOpen_compl
  obtain ⟨s,hs,hsub⟩ := Metric.isOpen_iff.mp ho x (fun hu => hu.elim he hx)
  obtain ⟨r,hr,hrs⟩ := exists_between hs
  let C := closedBall x r
  let V : Set (RealSpace (n+1)) := Fin.init ⁻¹' ball x r ∩ (fun z => z (Fin.last n)) ⁻¹' Ioo a b
  have h₁ : Disjoint C (stripBase K {a,b}) := Set.disjoint_left.mpr
    fun _ hy hm => hsub (closedBall_subset_ball hrs hy) (.inl hm)
  have h₂ : (Z : Set (RealSpace n)) ⊆ Cᶜ :=
    fun _ hy hm => hsub (closedBall_subset_ball hrs hm) (.inr hy)
  have hv : IsOpen V := (isOpen_ball.preimage CellChart.init_cont).inter
    (isOpen_Ioo.preimage (continuous_apply _))
  obtain ⟨z,⟨hz,hv'⟩,hz'⟩ := ht
  have hit : ((K : Set (RealSpace (n+1))) ∩ V).Nonempty :=
    ⟨z,hz,show Fin.init z ∈ ball x r from hz'.symm ▸ mem_ball_self hr,hv'⟩
  have ha := hp.eventually ((Compacts.isOpen_inter_nonempty_of_isOpen hv).mem_nhds hit)
  have hb := hq.eventually ((Compacts.isOpen_subsets_of_isOpen
    isClosed_closedBall.isOpen_compl).mem_nhds h₂)
  have hd : ∀ᶠ i in l, C ⊆ stripBase (p i) (Icc a b) := by
    filter_upwards [h,ha,hb,miss_strip hp isClosed_closedBall hc h₁] with i hi hA hB hE
    obtain ⟨u,hu,huc,hut⟩ := hA
    exact strip_full hi (convex_closedBall _ _).isPreconnected
      (Set.disjoint_left.mpr fun _ hw hz => hB hz hw) hE
      ⟨Fin.init u,ball_subset_closedBall huc,u,⟨hu,hut⟩,rfl⟩
  apply mem_interior_iff_mem_nhds.mpr
  apply mem_of_superset (ball_mem_nhds _ hr)
  intro y hy
  by_contra hn
  have hdis : Disjoint {y} (stripBase K (Icc a b)) := Set.disjoint_left.mpr
    fun _ hz => (mem_singleton_iff.mp hz).symm ▸ hn
  obtain ⟨i,hb,hd⟩ := (hd.and (miss_strip hp isClosed_singleton isClosed_Icc hdis)).exists
  exact Set.disjoint_left.mp hd (mem_singleton _) (hb (ball_subset_closedBall hy))

end

end SharpLN.Presentation
