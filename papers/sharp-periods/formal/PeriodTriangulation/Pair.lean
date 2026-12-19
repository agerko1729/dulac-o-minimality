module

public import PeriodTriangulation.Frame
public import PeriodCycles.Triangulation
public import PeriodCycles.Travel

@[expose] public section

/-!
# Products of relative pairs

Intersect the relative faces with the total faces.
Closedness of the relative locus is only needed at
one parameter when the labels are compatible.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Triangulating

open SharpLN.LN Set MeasureTheory Boxes Cycles Cycles.Size
open Volumes hiding Fits
open Cycles.Transport.Flags Cycles.Chains
open scoped Classical

open Transport CategoryTheory

variable {a m : ℕ} {X : Type} [TopologicalSpace X]
  {B : Bundle (RealSpace a) X} {W : Set (RealSpace a)} {F : Frame X m} {C : Chart W m}

theorem closed_of_relative {A Z : Set X} (h : Z ⊆ A) (hc : IsClosed {x : A | x.val ∈ Z}) :
    closure Z ∩ A ⊆ Z := by
  have he : Subtype.val '' {x : A | x.val ∈ Z} = Z :=
    Subset.antisymm (fun _ ⟨_,hz,he⟩ => he ▸ hz) (fun _ hz => ⟨⟨_,h hz⟩,hz,rfl⟩)
  have ht := Topology.IsEmbedding.subtypeVal.isInducing.closure_eq_preimage_closure_image {x : A | x.val ∈ Z}
  rw [he,hc.closure_eq] at ht
  rintro x ⟨hx,ha⟩
  have h' : (⟨x,ha⟩ : A) ∈ Subtype.val ⁻¹' closure Z := hx
  rwa [← ht] at h'

theorem faces_inter {V : Type} [Fintype V] (D E : Set (Face V)) :
    unionFaces (D ∩ E) = unionFaces D ∩ unionFaces E := by
  ext x
  constructor
  · rintro ⟨hx,i,⟨hi,he⟩,h⟩
    exact ⟨⟨hx,i,hi,h⟩,hx,i,he,h⟩
  · rintro ⟨⟨hx,i,hi,h₁⟩,_,j,hj,h₂⟩
    have he : i = j := Subtype.ext (h₁.symm.trans h₂)
    exact ⟨hx,i,⟨hi,he.symm ▸ hj⟩,h₁⟩

namespace Trivialization

variable (T : Trivialization F B C)

def insertAt (t : W) (x : B.space t.val) : B.total W := ⟨(t.val,x.val),t.2,x.2⟩

def fiber (t : W) : T.model ≃ₜ B.space t.val where
  toFun x := ⟨T.run (t,x),T.run_mem (t,x)⟩
  invFun x := T.project (insertAt t x)
  left_inv x := congrArg Prod.snd (T.homeo.symm_apply_apply (t,x))
  right_inv x := Subtype.ext (T.run_project (insertAt t x))
  continuous_toFun := (T.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _
  continuous_invFun := T.project_continuous.comp ((continuous_const.prodMk continuous_subtype_val).subtype_mk _)

def relative := T.parts B.locus ∩ T.parts B.boundary

variable (hr : C.Respects (F.image B.boundary))

include hr in
theorem preserves (t : W) (x : T.model) :
    x.val ∈ unionFaces T.relative ↔ (T.fiber t x).val ∈ B.boundary t.val := by
  rw [relative,faces_inter,mem_inter_iff,and_iff_right x.2]
  exact T.labels B.boundary hr (t,x)

def product : Product B W where
  Model := T.model
  relative := {x | x.val ∈ unionFaces T.relative}
  iso t ht := T.fiber ⟨t,ht⟩
  preserves t ht x := T.preserves hr ⟨t,ht⟩ x
  projection := ⟨T.project,T.project_continuous⟩
  inverse _ _ _ := rfl

theorem joint : (T.product hr).Joint := T.continuous

variable (hc : IsClosed {x : B.space T.point.val | x.val ∈ B.boundary T.point.val})

include hr hc in
theorem closed : closure (unionFaces T.relative) ∩ T.model ⊆ unionFaces T.relative := by
  apply closed_of_relative
  · rw [relative,faces_inter]
    exact inter_subset_left
  · have he : {x : T.model | x.val ∈ unionFaces T.relative} =
        (T.fiber T.point) ⁻¹' {x : B.space T.point.val | x.val ∈ B.boundary T.point.val} := by
      ext x
      exact T.preserves hr _ _
    rw [he]
    exact hc.preimage (T.fiber T.point).continuous

def triangulation : Triangulation B W where
  vertices := C.dim
  domain := T.parts B.locus
  boundary := T.relative
  closed := T.closed hr hc
  product := T.product hr
  identify := Iso.refl _

theorem triangulation_joint : (T.triangulation hr hc).product.Joint := T.joint hr

end Trivialization


end SharpPeriods.Triangulating
