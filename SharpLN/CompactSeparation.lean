module

public import Mathlib.Topology.Separation.Regular
public import Mathlib.Topology.Connected.CardComponents

/-!
# Separating finite samples of compact components

The components need not themselves be open. Finite clopen separation
on a compact set gives ambient disjoint open neighborhoods whose
frontiers miss that set.
-/

public section

set_option autoImplicit false

namespace SharpLN.Minima

open Set

variable {X : Type*} [TopologicalSpace X] [T2Space X]

theorem clopen_sample [CompactSpace X] {k : ℕ} (x : Fin k → X)
    (hi : Function.Injective (fun i => ConnectedComponents.mk (x i))) (i : Fin k) :
    ∃ C : Set X, IsClopen C ∧ x i ∈ C ∧ ∀ j, i ≠ j → x j ∉ C := by
  have hex (j : Fin k) : ∃ C : Set X, IsClopen C ∧ x i ∈ C ∧ (i ≠ j → x j ∉ C) := by
    by_cases h : i = j
    · exact ⟨univ, isClopen_univ, mem_univ _, fun hn => (hn h).elim⟩
    have hj : x j ∉ connectedComponent (x i) :=
      fun hh => h (hi (ConnectedComponents.coe_eq_coe'.mpr hh).symm)
    rw [connectedComponent_eq_iInter_isClopen, mem_iInter, not_forall] at hj
    obtain ⟨C, hC⟩ := hj
    exact ⟨C, C.prop.1, C.prop.2, fun _ => hC⟩
  choose C hc hci hcj using hex
  exact ⟨⋂ j, C j, isClopen_iInter_of_finite hc, mem_iInter.mpr hci,
    fun j hn hh => hcj j hn (mem_iInter.mp hh j)⟩

theorem separate_sample [NormalSpace X] {K : Set X} (hk : IsCompact K)
    {k : ℕ} (x : Fin k → K)
    (hi : Function.Injective (fun i => ConnectedComponents.mk (x i))) :
    ∃ U : Fin k → Set X, (∀ i, IsOpen (U i) ∧ (x i).val ∈ U i) ∧
      (∀ i j, i ≠ j → Disjoint (U i) (U j)) ∧
      (∀ i, K ∩ closure (U i) ⊆ U i) := by
  classical
  let : CompactSpace K := isCompact_iff_compactSpace.mp hk
  choose C hc hx hy using clopen_sample x hi
  have sep (i : Fin k) :
      ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧
        Subtype.val '' C i ⊆ U ∧ Subtype.val '' (C i)ᶜ ⊆ V ∧ Disjoint U V := by
    apply normal_separation
      (((hc i).1.isCompact.image continuous_subtype_val).isClosed)
      (((hc i).2.isClosed_compl.isCompact.image continuous_subtype_val).isClosed)
    apply Set.disjoint_left.mpr
    rintro z ⟨a, ha, rfl⟩ ⟨b, hb, he⟩
    exact hb (Subtype.ext he.symm ▸ ha)
  choose U V hU hV hu hv hd using sep
  let W (i : Fin k) := U i ∩ ⋂ j, ⋂ (_ : j ≠ i), V j
  have hv' {i j : Fin k} (hn : j ≠ i) : W i ⊆ V j :=
    fun _ h => mem_iInter.mp (mem_iInter.mp h.2 j) hn
  have clear (A B : Set X) (ho : IsOpen B) (hd : Disjoint A B) : Disjoint (closure A) B :=
    Set.disjoint_left.mpr fun _ ha hb =>
      (closure_minimal (Set.disjoint_left.mp hd) ho.isClosed_compl ha) hb
  refine ⟨W, ?_, ?_, ?_⟩
  · intro i
    refine ⟨(hU i).inter (isOpen_iInter_of_finite fun j =>
      isOpen_iInter_of_finite fun _ => hV j), hu i ⟨x i, hx i, rfl⟩, ?_⟩
    exact mem_iInter.mpr fun j => mem_iInter.mpr fun hn => hv j ⟨x i, hy j i hn, rfl⟩
  · exact fun i j hn => (hd i).mono inter_subset_left (hv' hn)
  · rintro i z ⟨hz, hcl⟩
    have hz' (j : Fin k) : z ∈ U j ∨ z ∈ V j := by
      by_cases hc' : (⟨z,hz⟩ : K) ∈ C j
      · exact .inl (hu j ⟨⟨z,hz⟩, hc', rfl⟩)
      · exact .inr (hv j ⟨⟨z,hz⟩, hc', rfl⟩)
    refine ⟨(hz' i).resolve_right ?_, mem_iInter.mpr fun j => mem_iInter.mpr fun hn => ?_⟩
    · exact Set.disjoint_left.mp (clear _ _ (hV i) (hd i)) (closure_mono inter_subset_left hcl)
    · exact (hz' j).resolve_left
        (Set.disjoint_left.mp (clear _ _ (hU j) (hd j).symm) (closure_mono (hv' hn) hcl))

end SharpLN.Minima
