module

public import SharpLN.CompactSources

@[expose] public section

/-!
# Compact exhaustions (§7.3)

An increasing sequence of compact sets converges in the Vietoris
topology when the closure of its union is compact. Uniform source
costs and a component bound give a presentation of this closure.
-/

namespace SharpLN.Presentation

open LN Filtration Set TopologicalSpace Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

variable {n F D : ℕ} {R : Blocks} {E : ℕ → ℕ}

theorem increasing_limit {T : Type*} [TopologicalSpace T] {p : ℕ → Compacts T}
    (hm : Monotone p) {L : Compacts T} (he : closure (⋃ i, (p i : Set T)) = L) :
    Tendsto p atTop (𝓝 L) := by
  intro U hU
  rw [Compacts.isTopologicalBasis.mem_nhds_iff, exists_mem_image] at hU
  obtain ⟨v, ⟨hfin, hopen⟩, ⟨hsub, hhit⟩, hU⟩ := hU
  have hmeet : ∀ᶠ i in atTop, ∀ V ∈ v, ((p i : Set T) ∩ V).Nonempty := by
    apply (eventually_all_finite hfin).mpr
    intro V hV
    obtain ⟨x, hx, hx'⟩ := hhit V hV
    rw [← he] at hx
    obtain ⟨y, hy, hy'⟩ := mem_closure_iff.mp hx V (hopen V hV) hx'
    obtain ⟨j, hj⟩ := mem_iUnion.mp hy'
    filter_upwards [eventually_ge_atTop j] with i hi
    exact ⟨y, hm hi hj, hy⟩
  change ∀ᶠ i in atTop, p i ∈ U
  filter_upwards [hmeet] with i hi
  refine hU ⟨?_, hi⟩
  intro x hx
  apply hsub
  rw [← he]
  exact subset_closure (mem_iUnion_of_mem i hx)

def fullDegree (E : ℕ → ℕ) (F D : ℕ) := (D+2)^E F * (D+1) + 1

theorem SourceEstimate.primitive (h : SourceEstimate R E) {K : Compact n}
    (hk : sources R n (K : Set (RealSpace n)) F D) :
    K ∈ Presentation.primitive (sources R) n F (fullDegree E F D) := by
  obtain ⟨L, hL, he⟩ := primitive_selection (Function.Embedding.refl _) K hk.1 hk.1
    hk (h _ _ _ _ hk) (K : Set (RealSpace n)) subset_rfl (fun x _ => connectedComponentIn_subset _ x)
  have he' : L = K := by
    apply SetLike.coe_injective
    change (L : Set (RealSpace n)) = id '' (K : Set (RealSpace n)) at he
    simpa using he
  exact he' ▸ hL

theorem SourceEstimate.exhaustion (h : SourceEstimate R E) {p : ℕ → Compact n}
    (hm : Monotone p) (hp : ∀ i, sources R n (p i : Set (RealSpace n)) F D)
    {L : Compact n} (he : closure (⋃ i, (p i : Set (RealSpace n))) = L) :
    L ∈ family (sources R) n F (fullDegree E F D) :=
  family_closed.mem_of_tendsto (increasing_limit hm he)
    (Eventually.of_forall fun i => subset_closure (h.primitive (hp i)))

/-- If the base support is cut out of its compact closure by removing
a compact set, intersecting with a relatively closed graph introduces
no additional missing frontier. -/
theorem frontier_eq {T : Type*} [TopologicalSpace T] (W H G : Set T)
    (hH : IsClosed (W ∩ H)) :
    closure ((W \ G) ∩ H) \ ((W \ G) ∩ H) = closure ((W \ G) ∩ H) ∩ G := by
  have hh : closure ((W \ G) ∩ H) ⊆ W ∩ H :=
    closure_minimal (inter_subset_inter_left H sdiff_subset) hH
  ext x
  constructor
  · rintro ⟨hx, hn⟩
    obtain ⟨hw, hg⟩ := hh hx
    exact ⟨hx, by_contra fun h => hn ⟨⟨hw, h⟩, hg⟩⟩
  · exact fun h => ⟨h.1, fun hx => hx.1.2 h.2⟩

end

end SharpLN.Presentation
