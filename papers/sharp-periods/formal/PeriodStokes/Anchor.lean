module

public import PeriodStokes.Core

@[expose] public section

/-!
# Including a prescribed compact subset in the barycentric core
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Stokes

open SharpLN.LN Set MeasureTheory Cycles Volumes Filter
open scoped Topology

open Chains Transport Transport.Flags Boxes Triangulating

namespace Core

variable {a m N : ℕ} {X : Type} [TopologicalSpace X] {B : Bundle (RealSpace a) X}
  {F : Frame X m} {W : Set (RealSpace a)} {C : Chart W m} {t : RealSpace a}

def label (P : Set (B.space t)) (u : RealSpace a) := B.locus u ∩ (Subtype.val '' P)

omit [TopologicalSpace X] in
theorem label_mem (P : Set (B.space t)) (x : B.space t) : x.val ∈ label P t ↔ x ∈ P := by
  simp only [label,mem_inter_iff,x.property,true_and,mem_image,Subtype.val_injective.eq_iff,exists_eq_right]

theorem label_eq (P : Set (B.space t)) :
    F.incidence (label P) = F.incidence B.locus ∩ suffix ⁻¹' (F.fiber B t '' P) := by
  ext z
  change suffix z ∈ F.map '' (B.locus (initial z) ∩ (Subtype.val '' P)) ↔ _
  rw [image_inter F.embedding.injective,image_image]
  rfl

variable (L : Trivialization F B C) {P : Set (B.space t)} (hp : C.Respects (F.image (label P)))
  (ht : t ∈ W)

theorem label_sub : L.parts (label P) ⊆ L.parts B.locus := by
  apply C.parts_mono _ L.point
  apply packed_mono
  rw [label_eq]
  exact inter_subset_left

include hp in
theorem label_iff (x : L.model) :
    x.val ∈ unionFaces (L.parts (label P)) ↔ L.fiber ⟨t,ht⟩ x ∈ P :=
  (L.labels _ hp (⟨t,ht⟩,x)).trans (label_mem P (L.fiber ⟨t,ht⟩ x))

include hp ht in
theorem label_compact (hk : IsCompact P) : IsCompact (unionFaces (L.parts (label P))) := by
  let e := L.fiber ⟨t,ht⟩
  have he : unionFaces (L.parts (label P)) = (fun y => (e.symm y).val) '' P := by
    ext x
    constructor
    · intro hx
      have hx' : x ∈ L.model := ⟨hx.1,by obtain ⟨u,hu,hx⟩ := hx.2; exact ⟨u,label_sub L hu,hx⟩⟩
      let y : L.model := ⟨x,hx'⟩
      exact ⟨e y,(label_iff L hp ht y).mp hx,congrArg Subtype.val (e.symm_apply_apply y)⟩
    · rintro ⟨y,hy,rfl⟩
      exact (label_iff L hp ht (e.symm y)).mpr (by rwa [e.apply_symm_apply])
  rw [he]
  exact hk.image (continuous_subtype_val.comp e.symm.continuous)

include hp in
theorem label_range (hk : IsCompact P) (hr : C.Respects (F.image B.boundary))
    (hc : IsClosed {x : B.space L.point.val | x.val ∈ B.boundary L.point.val}) :
    P ⊆ range (underlying ((L.triangulation hr hc).inFiber t ht)) := by
  intro y hy
  let e := L.fiber ⟨t,ht⟩
  have hx := (label_iff L hp ht (e.symm y)).mpr (by rwa [e.apply_symm_apply])
  obtain ⟨z,hz⟩ := contained (E := L.relative) (label_sub L) (label_compact L hp ht hk).isClosed (e.symm y) hx
  refine ⟨z,?_⟩
  exact (congrArg e hz).trans (e.apply_symm_apply y)

end Core

end SharpPeriods.Stokes
