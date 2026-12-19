module

public import PeriodCycles.ClosedCore
public import PeriodCycles.Weights

@[expose] public section

/-!
# A finite core for arbitrary unions of open faces

The barycentric map is a homeomorphism of the full
simplex. The support formula restricts it to any union
of relatively open faces, including the empty union.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Cycles

open CategoryTheory Set

namespace Transport

namespace Flags

open scoped Classical

variable {V : Type} [Fintype V] {D E : Set (Face V)}

/-- A union of relatively open coordinate faces. -/
def unionFaces (D : Set (Face V)) : Set (Vector V) :=
  {x | x ∈ std V ∧ ∃ F ∈ D, support x = F.val}

def baryMap (V : Type) [Fintype V] : C(↥(core (univ : Set (Face V))),↥(std V)) :=
  ⟨fun x => ⟨blend x.val,blend_mem x.property.1⟩,
    (continuous_blend.comp continuous_subtype_val).subtype_mk _⟩

theorem baryMap_bijective (V : Type) [Fintype V] : Function.Bijective (baryMap V) := by
  constructor
  · intro x y he
    exact Subtype.ext (blend_inj x.2.1.1 x.2.2.1 y.2.1.1 y.2.2.1 (congrArg Subtype.val he))
  · intro y
    obtain ⟨x,hx,ho,he⟩ := blend_surj y.2.1
    have h : x ∈ core univ := ⟨⟨hx,by rw [← blend_sum,he,y.2.2]⟩,ho,fun _ _ => mem_univ _⟩
    exact ⟨⟨x,h⟩,Subtype.ext he⟩

def subdivision (V : Type) [Fintype V] : ↥(core (univ : Set (Face V))) ≃ₜ ↥(std V) := by
  letI : CompactSpace (core (univ : Set (Face V))) := isCompact_iff_compactSpace.mp (compact_core _)
  let e := Equiv.ofBijective (baryMap V) (baryMap_bijective V)
  exact Continuous.homeoOfEquivCompactToT2 (f := e) (baryMap V).continuous

theorem blend_mem_faces {x : Vector (Face V)} (hx : x ∈ core univ) :
    blend x ∈ unionFaces D ↔ x ∈ inside D := by
  obtain ⟨F,hF⟩ := exists_last hx.1 hx.2.1
  constructor
  · rintro ⟨_,G,hG,he⟩
    have h : G = F := Subtype.ext (he.symm.trans (last_support hx.1.1 hF))
    exact ⟨hx.1,hx.2.1,F,h ▸ hG,hF⟩
  · rintro ⟨_,_,G,hG,h⟩
    exact ⟨blend_mem hx.1,G,hG,last_support hx.1.1 h⟩

theorem inside_full {x : Vector (Face V)} (hx : x ∈ inside D) : x ∈ core univ :=
  ⟨hx.1,hx.2.1,fun _ _ => mem_univ _⟩

theorem blend_maps (D : Set (Face V)) : MapsTo blend (inside D) (unionFaces D) :=
  fun _ hx => (blend_mem_faces (inside_full hx)).mpr hx

def onFaces (D : Set (Face V)) : ↥(inside D) ≃ₜ ↥(unionFaces D) := by
  let i : C(↥(inside D),↥(core (univ : Set (Face V)))) :=
    ⟨fun x => ⟨x.val,inside_full x.property⟩,continuous_subtype_val.subtype_mk _⟩
  let j : C(↥(unionFaces D),↥(std V)) :=
    ⟨fun y => ⟨y.val,y.property.1⟩,continuous_subtype_val.subtype_mk _⟩
  let e := subdivision V
  have h (y : unionFaces D) : (e.symm (j y)).val ∈ inside D := by
    apply (blend_mem_faces (e.symm (j y)).property).mp
    change (e (e.symm (j y))).val ∈ unionFaces D
    rw [e.apply_symm_apply]
    exact y.property
  exact {
    toFun := fun x => ⟨blend x.val,blend_maps D x.property⟩
    invFun := fun y => ⟨(e.symm (j y)).val,h y⟩
    left_inv := fun x => Subtype.ext
      (congrArg (fun z : core (univ : Set (Face V)) => z.val) (e.symm_apply_apply (i x)))
    right_inv := fun y => Subtype.ext (congrArg (fun z : std V => z.val) (e.apply_symm_apply (j y)))
    continuous_toFun := (continuous_blend.comp continuous_subtype_val).subtype_mk _
    continuous_invFun := (continuous_subtype_val.comp (e.symm.continuous.comp j.continuous)).subtype_mk _ }

abbrev facePair (D E : Set (Face V)) := pair {x : unionFaces D | x.val ∈ unionFaces E}

def faceIso (D E : Set (Face V)) : original D E ≅ facePair D E :=
  ofHomeomorph (onFaces D) (fun x => (blend_mem_faces (inside_full x.property)).symm)

theorem lower_of_closed_faces (h : closure (unionFaces E) ∩ unionFaces D ⊆ unionFaces E) : Lower D E := by
  apply lower_of_closed
  intro x hx
  exact (blend_mem_faces (inside_full hx.2)).mp (h
    ⟨(blend_maps E).closure continuous_blend hx.1,blend_maps D hx.2⟩)

def coreMap (D E : Set (Face V)) : finitePart D E ⟶ facePair D E :=
  inclusion D E ≫ (faceIso D E).hom

theorem coreMap_iso (h : closure (unionFaces E) ∩ unionFaces D ⊆ unionFaces E) (n : ℕ) :
    IsIso ((singular n).map (coreMap D E)) := by
  have : IsIso ((singular n).map (inclusion D E)) := (retractIso (lower_of_closed_faces h) n).isIso_hom
  rw [coreMap,Functor.map_comp]
  infer_instance

end Flags

end Transport

end SharpPeriods.Cycles
