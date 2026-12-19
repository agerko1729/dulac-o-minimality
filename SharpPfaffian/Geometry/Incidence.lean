module

public import SharpPfaffian.Geometry.RecoveryTopology

@[expose] public section

/-!
# Component labels and incidence

A finite connected cover has the same components at two
parameters whenever the incidences of the covering sets
with one another's closures are unchanged. No enumeration
of paths or of label subsets is needed.
-/

namespace SharpLN.Triangular

open Set

set_option autoImplicit false

variable {X ι : Type*} [TopologicalSpace X]

private theorem connected_incidence {S T : Set X} (hs : IsPreconnected S) (ht : IsPreconnected T)
    (hi : (S ∩ closure T).Nonempty) : IsPreconnected (S ∪ T) := by
  obtain ⟨x,hx,hx'⟩ := hi
  have hp : IsPreconnected (T ∪ {x}) :=
    ht.subset_closure subset_union_left (union_subset subset_closure (singleton_subset_iff.mpr hx'))
  have he : S ∪ T = S ∪ (T ∪ {x}) := by
    rw [← union_assoc,union_eq_left.mpr (singleton_subset_iff.mpr (show x ∈ S ∪ T from Or.inl hx))]
  rw [he]
  exact hs.union' ⟨x,hx,Or.inr rfl⟩ hp

/-- A common component label forces all other labels of a
connected selection to agree. The converse follows by
interchanging the two parameters. -/
theorem propagate_incidence [Finite ι] {A B : ι → Set X} {C D : Set X}
    (hc : IsPreconnected C) (hcov : C ⊆ ⋃ i, A i) (hb : ∀ i, IsPreconnected (B i))
    (hsat : ∀ S : Set X, IsPreconnected S → S ⊆ (⋃ i, B i) → (S ∩ D).Nonempty → S ⊆ D)
    (he : ∀ i j, (A i ∩ closure (A j)).Nonempty → (B i ∩ closure (B j)).Nonempty)
    {k : ι} (hk : (A k ∩ C).Nonempty) (hk' : (B k ∩ D).Nonempty) :
    ∀ i, (A i ∩ C).Nonempty → (B i ∩ D).Nonempty := by
  let P := fun i => (B i ∩ D).Nonempty
  have stable (i j : ι) (hi : (A i ∩ closure (A j)).Nonempty) : P i ↔ P j := by
    have hij := he i j hi
    have ht := hsat (B i ∪ B j) (connected_incidence (hb i) (hb j) hij)
      (union_subset (subset_iUnion B i) (subset_iUnion B j))
    obtain ⟨x,hx,hx'⟩ := hij
    obtain ⟨y,_,hy⟩ := mem_closure_iff.mp hx' univ isOpen_univ (mem_univ _)
    constructor
    · rintro ⟨z,hz,hz'⟩
      exact ⟨y,hy,ht ⟨z,Or.inl hz,hz'⟩ (Or.inr hy)⟩
    · rintro ⟨z,hz,hz'⟩
      exact ⟨x,hx,ht ⟨z,Or.inr hz,hz'⟩ (Or.inl hx)⟩
  let U := ⋃ i : {i // P i}, closure (A i.val)
  let V := ⋃ i : {i // ¬ P i}, closure (A i.val)
  have hu : IsClosed U := isClosed_iUnion_of_finite fun _ => isClosed_closure
  have hv : IsClosed V := isClosed_iUnion_of_finite fun _ => isClosed_closure
  have hin : C ⊆ U ∪ V := by
    intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hcov hx)
    by_cases h : P i
    · exact .inl (mem_iUnion_of_mem (⟨i,h⟩ : {i // P i}) (subset_closure hi))
    · exact .inr (mem_iUnion_of_mem (⟨i,h⟩ : {i // ¬ P i}) (subset_closure hi))
  have hU (i : ι) : (A i ∩ U).Nonempty → P i := by
    rintro ⟨z,hz,hu⟩
    obtain ⟨j,hj⟩ := mem_iUnion.mp hu
    exact (stable i j ⟨z,hz,hj⟩).mpr j.property
  have hV (i : ι) : (A i ∩ V).Nonempty → ¬ P i := by
    rintro ⟨z,hz,hv⟩ hi
    obtain ⟨j,hj⟩ := mem_iUnion.mp hv
    exact j.property ((stable i j ⟨z,hz,hj⟩).mp hi)
  have hd : C ∩ (U ∩ V) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro x ⟨hx,hu,hv⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hcov hx)
    exact hV i ⟨x,hi,hv⟩ (hU i ⟨x,hi,hu⟩)
  rcases isPreconnected_iff_subset_of_disjoint_closed.mp hc U V hu hv hin hd with h | h
  · exact fun i hi => hU i (hi.mono (inter_subset_inter_right _ h))
  · exact (hV k (hk.mono (inter_subset_inter_right _ h)) hk').elim

end SharpLN.Triangular
