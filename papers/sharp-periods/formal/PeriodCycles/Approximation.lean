module

public import PeriodCycles.Small
public import PeriodCycles.Carrier

@[expose] public section

/-!
# Finite simplicial representatives of every relative class

After sufficiently many subdivisions, round the
vertices of the chain. The resulting chain, the
connecting homotopy, and its side term lift from the
ambient space to the complex and its relative part.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Cycles

open CategoryTheory Set Transport Transport.Flags

namespace Chains

open scoped Classical

variable {V : Type} [Fintype V] {n : ℕ}

theorem reflect_push {α β : Type} {f : α → β} (hf : Function.Injective f) {T : Set β} {c : Free α}
    (h : push f c ∈ supports T) : c ∈ supports (f ⁻¹' T) := by
  intro i hi
  apply h
  change f i ∈ (push f c).support
  rw [Finsupp.mem_support_iff,push,Finsupp.lmapDomain_apply,Finsupp.mapDomain_apply_of_injective hf]
  exact Finsupp.mem_support_iff.mp hi

theorem reflect_mapping {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {f : C(X,Y)}
    (hf : Function.Injective f) {T : Set (Simp Y n)} {c : Chain X n}
    (h : mapping f n c ∈ supports T) : c ∈ supports ((fun σ => f.comp σ) ⁻¹' T) := by
  refine reflect_push ?_ h
  intro σ τ he
  ext x
  exact hf (DFunLike.congr_fun he x)

def pieces (A : Set (Vector V)) (n : ℕ) : Set (Simp A n) :=
  (fun σ => (incl A).comp σ) ⁻¹' geometric V n

abbrev part (A Z : Set (Vector V)) : Set A := {x | x.val ∈ Z}

theorem small_ambient (A : Set (Vector V)) (hA : A ⊆ std V) (B : Set A) (v : H B n) :
    ∃ c, Represents B n c v ∧ mapping (incl A) n c ∈ supports (admissible V n) := by
  let R : Set (↥A × ↥A) := Prod.map Subtype.val Subtype.val ⁻¹' near V
  have ho : IsOpen R := (near_open V).preimage (continuous_subtype_val.prodMap continuous_subtype_val)
  obtain ⟨c,hc,he⟩ := small_representative ho (fun x => near_self (hA x.2)) v
  refine ⟨c,he,supports_push ?_ hc⟩
  exact fun σ hσ => ⟨fun x => hA (σ x).property,hσ⟩

theorem side_relative {A Z : Set (Vector V)} (hz : Downward Z) {c : Chain A n} {v : H (part A Z) n}
    (h : Represents (part A Z) n c v) (hc : mapping (incl A) n c ∈ supports (admissible V n)) :
    sideMap rounded n (mapping (incl A) n c) ∈ supports (within Z n) := by
  cases n with
  | zero => exact Submodule.zero_mem _
  | succ n =>
    apply connecting_mem hz (boundary_support (fun _ h i => admissible_face h i) hc)
    rw [boundary_mapping]
    refine supports_push ?_ (boundary_relative _ _ h)
    exact fun _ hσ => hσ

/-- All dimensions, arbitrary complex coefficients. The
generator set comes from ordered lists of vertices and
does not depend on the original singular chain. -/
theorem simplicial_representative (A Z : Set (Vector V)) (hA : A ⊆ std V)
    (ha : Downward A) (hz : Downward Z) (v : H (part A Z) n) :
    ∃ c ∈ supports (pieces A n), Represents (part A Z) n c v := by
  obtain ⟨c,hc,hs⟩ := small_ambient A hA _ v
  let x := mapping (incl A) n c
  have hx : x ∈ supports (within A n) := mapping_within (incl A) (fun y => y.property) _
  have hu := straightening_mem ha hs hx
  have hw := connecting_mem ha hs hx
  have hz' := side_relative hz hc hs
  have he : straightening rounded n x ∈ (mapping (incl A) n).range := by
    rw [mapping_range]
    exact supports_mono inter_subset_right hu
  obtain ⟨e,he⟩ := he
  rw [← mapping_range] at hw
  obtain ⟨w,hw⟩ := hw
  refine ⟨e,reflect_mapping (f := incl A) Subtype.val_injective (he.symm ▸ supports_mono inter_subset_left hu),?_⟩
  have hd : mapping (incl A) n (c - e - boundary A n w) = sideMap rounded n x := by
    rw [map_sub,map_sub,he,← boundary_mapping,hw,boundary_connecting]
    exact sub_sub_cancel _ _
  have hr : c - e - boundary A n w ∈ supports (within (part A Z) n) :=
    reflect_mapping (f := incl A) Subtype.val_injective (hd.symm ▸ hz')
  have hh := residue_relative (part A Z) n hr
  rw [map_sub,map_sub,residue_boundary,sub_zero,sub_eq_zero] at hh
  exact hh.symm.trans hc

end Chains

end SharpPeriods.Cycles
