module

public import Mathlib.Topology.Sets.VietorisTopology
public import Mathlib.Topology.Maps.Proper.CompactlyGenerated
public import SharpLN.Cells

@[expose] public section

/-!
# Component selection in limits of compact sets (§7.1)

Work in the Vietoris topology on compact subsets. On Euclidean
space it agrees with the Hausdorff topology and isolates the empty
set. Empty parts allow equal-length tuples in a family of unions.
For the use of compact limits of projected components, §7 cites
Lion–Rolin (1998), Speissegger (1999), and Binyamini–Vorobjov
(arXiv:2004.06411v2).
-/

namespace SharpLN.Presentation

open Set TopologicalSpace

set_option autoImplicit false

noncomputable section

variable {T : Type*} [TopologicalSpace T] {D : ℕ}

theorem mem_parts (q : Fin D → Compacts T) (s : Finset (Fin D)) (x : T) :
    x ∈ (↑(s.sup q) : Set T) ↔ ∃ i ∈ s, x ∈ (q i : Set T) := by
  simp [Compacts.coe_finset_sup, Finset.sup_eq_iSup]

theorem continuous_parts (s : Finset (Fin D)) :
    Continuous (fun q : Fin D → Compacts T => s.sup q) :=
  Continuous.finset_sup_apply (fun i _ => continuous_apply i)

variable [T2Space T]

/-- A limit of connected (possibly empty) compact sets is preconnected. -/
theorem closed_preconnected : IsClosed {K : Compacts T | IsPreconnected (K : Set T)} := by
  apply isClosed_of_closure_subset
  intro K hK
  apply isPreconnected_closed_iff.mpr
  rintro U V hU hV hsub ⟨x, hx, hxU⟩ ⟨y, hy, hyV⟩
  by_contra he
  have hd : Disjoint ((K : Set T) ∩ U) ((K : Set T) ∩ V) :=
    Set.disjoint_left.mpr (fun z hz hz' => he ⟨z, hz.1, hz.2, hz'.2⟩)
  obtain ⟨P, Q, hP, hQ, hKP, hKQ, hpq⟩ :=
    SeparatedNhds.of_isCompact_isCompact (K.isCompact.inter_right hU)
      (K.isCompact.inter_right hV) hd
  let W := {L : Compacts T | (L : Set T) ⊆ P ∪ Q ∧
    ((L : Set T) ∩ P).Nonempty ∧ ((L : Set T) ∩ Q).Nonempty}
  have hW : IsOpen W :=
    (Compacts.isOpen_subsets_of_isOpen (hP.union hQ)).inter
      ((Compacts.isOpen_inter_nonempty_of_isOpen hP).inter
        (Compacts.isOpen_inter_nonempty_of_isOpen hQ))
  have hKW : K ∈ W :=
    ⟨fun _ hz => (hsub hz).imp (fun hu => hKP ⟨hz, hu⟩) (fun hv => hKQ ⟨hz, hv⟩),
      ⟨x, hx, hKP ⟨hx, hxU⟩⟩, ⟨y, hy, hKQ ⟨hy, hyV⟩⟩⟩
  obtain ⟨L, hs, hl⟩ := mem_closure_iff.mp hK W hW hKW
  obtain ⟨z, _, hzP, hzQ⟩ := hl P Q hP hQ hs.1 hs.2.1 hs.2.2
  exact Set.disjoint_left.mp hpq hzP hzQ

variable [LocallyCompactSpace T]

/-- The union map on tuples is proper. Indeed every part lies in
the compact union of all targets from a compact target family. -/
theorem proper_parts : IsProperMap (fun q : Fin D → Compacts T => Finset.univ.sup q) := by
  apply isProperMap_iff_isCompact_preimage.mpr
  have hc := continuous_parts (T := T) (Finset.univ : Finset (Fin D))
  refine ⟨hc, fun B hB => ?_⟩
  let K : Set T := ⋃ L ∈ B, (L : Set T)
  have hK : IsCompact K := Compacts.isCompact_biUnion_coe_of_isCompact hB
  have hbox : IsCompact {q : Fin D → Compacts T | ∀ i, (q i : Set T) ⊆ K} :=
    isCompact_pi_infinite (fun _ => Compacts.isCompact_subsets_of_isCompact hK)
  refine hbox.of_isClosed_subset (hB.isClosed.preimage hc) ?_
  intro q hq i x hx
  exact mem_iUnion₂_of_mem hq ((mem_parts q Finset.univ x).mpr ⟨i, Finset.mem_univ i, hx⟩)

/-- Limits of unions lift to limits of entire tuples. This removes
any need to bound a common ambient box in terms of the format. -/
theorem limit_parts (S : Set (Fin D → Compacts T)) {K : Compacts T}
    (hK : K ∈ closure ((fun q => Finset.univ.sup q) '' S)) :
    ∃ q ∈ closure S, Finset.univ.sup q = K := by
  exact closure_minimal (image_mono subset_closure)
    (proper_parts.isClosedMap _ isClosed_closure) hK

/-- A primitive presentation has at most `D` connected terms.
Any sublist is allowed at the same cost. -/
def HasTerms (B : Set (Compacts T)) (D : ℕ) (K : Compacts T) : Prop :=
  ∃ q : Fin D → Compacts T, Finset.univ.sup q = K ∧
    (∀ i, IsPreconnected (q i : Set T)) ∧ (∀ s : Finset (Fin D), s.sup q ∈ B)

/-- Simultaneous limits preserve preconnectedness and the option
of keeping any subfamily. The parameter family itself can vary. -/
theorem limit_terms {B : Set (Compacts T)} (hB : ∀ K ∈ B, HasTerms B D K)
    {K : Compacts T} (hK : K ∈ closure B) : HasTerms (closure B) D K := by
  let S := {q : Fin D → Compacts T | (∀ i, IsPreconnected (q i : Set T)) ∧
    ∀ s : Finset (Fin D), s.sup q ∈ B}
  have hb : B ⊆ (fun q => Finset.univ.sup q) '' S := by
    intro L hL
    obtain ⟨q, he, hp, hm⟩ := hB L hL
    exact ⟨q, ⟨hp, hm⟩, he⟩
  obtain ⟨q, hq, he⟩ := limit_parts S (closure_mono hb hK)
  refine ⟨q, he, fun i => ?_, fun s => ?_⟩
  · have ht : S ⊆ (fun v => v i) ⁻¹' {L : Compacts T | IsPreconnected (L : Set T)} :=
      fun _ h => h.1 i
    exact closure_minimal ht (closed_preconnected.preimage (continuous_apply i)) hq
  · have ht : S ⊆ (fun v => s.sup v) ⁻¹' closure B :=
      fun _ h => subset_closure (h.2 s)
    exact closure_minimal ht (isClosed_closure.preimage (continuous_parts s)) hq

/-- Number of components of a limit. -/
theorem limit_components {B : Set (Compacts T)} (hB : ∀ K ∈ B, HasTerms B D K)
    {K : Compacts T} (hK : K ∈ closure B) :
    ENat.card (ConnectedComponents (K : Set T)) ≤ D := by
  obtain ⟨q, rfl, hp, _⟩ := limit_terms hB hK
  apply Filtration.components_of_cover (fun i => (q i : Set T)) hp
  intro x hx
  obtain ⟨i, hi, hxi⟩ := (mem_parts _ _ _).mp hx
  exact ⟨i, hxi, fun y hy => (mem_parts _ _ _).mpr ⟨i, hi, hy⟩⟩

/-- Any subunion of components is again a compact limit at
the same pair of costs. No definability is assumed. -/
theorem select_limit {B : Set (Compacts T)} (hB : ∀ K ∈ B, HasTerms B D K)
    {K : Compacts T} (hK : K ∈ closure B) {Y : Set T} (hY : Y ⊆ (K : Set T))
    (hsat : ∀ x ∈ Y, connectedComponentIn (K : Set T) x ⊆ Y) :
    ∃ L ∈ closure B, (L : Set T) = Y := by
  classical
  obtain ⟨q, rfl, hp, hm⟩ := limit_terms hB hK
  let s := Finset.univ.filter (fun i => (q i : Set T) ⊆ Y)
  refine ⟨s.sup q, hm s, ?_⟩
  ext x
  rw [mem_parts]
  constructor
  · rintro ⟨i, hi, hx⟩
    exact (Finset.mem_filter.mp hi).2 hx
  · intro hx
    obtain ⟨i, hi, hxi⟩ := (mem_parts _ _ _).mp (hY hx)
    have hsub : (q i : Set T) ⊆ (↑(Finset.univ.sup q) : Set T) :=
      fun y hy => (mem_parts _ _ _).mpr ⟨i, hi, hy⟩
    exact ⟨i, Finset.mem_filter.mpr
      ⟨hi, ((hp i).subset_connectedComponentIn hxi hsub).trans (hsat x hx)⟩, hxi⟩

end

end SharpLN.Presentation
