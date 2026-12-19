module

public import PeriodTriangulation.Chart

@[expose] public section

/-!
# Numbered vertices of an abstract chart

Numbering commutes with passing to open faces
and requires only a coordinate permutation.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Triangulating

open SharpLN.LN Set MeasureTheory Boxes Cycles Cycles.Size
open Volumes hiding Fits
open Cycles.Transport.Flags Cycles.Chains
open scoped Classical

namespace Chart

variable {a m : ℕ} {W : Set (RealSpace a)} (C : Chart W m)

def number := Fintype.equivFin C.V

def vector (x : RealSpace C.dim) : Vector C.V := x ∘ C.number

def tuple (x : Vector C.V) : RealSpace C.dim := x ∘ C.number.symm

@[simp] theorem tuple_vector (x : RealSpace C.dim) : C.tuple (C.vector x) = x := by
  funext i
  simp [tuple,vector]

@[simp] theorem vector_tuple (x : Vector C.V) : C.vector (C.tuple x) = x := by
  funext i
  simp [tuple,vector]

theorem continuous_vector : Continuous C.vector := continuous_pi fun i => continuous_apply (C.number i)

theorem continuous_tuple : Continuous C.tuple := continuous_pi fun i => continuous_apply (C.number.symm i)

theorem vector_std (x : RealSpace C.dim) : C.vector x ∈ std C.V ↔ x ∈ std (Fin C.dim) := by
  have h : (∑ i, C.vector x i) = ∑ j, x j := Equiv.sum_comp C.number x
  change ((∀ i, 0 ≤ C.vector x i) ∧ ∑ i, C.vector x i = 1) ↔ _
  rw [h]
  refine and_congr_left (fun _ => ⟨fun h' i => ?_,fun h' i => h' _⟩)
  simpa only [vector,Function.comp_apply,Equiv.apply_symm_apply] using h' (C.number.symm i)

theorem vector_support {x y : RealSpace C.dim} (h : support x = support y) :
    support (C.vector x) = support (C.vector y) := by
  ext i
  rw [mem_support,mem_support]
  exact support_same h (C.number i)

theorem vector_saturated {S : Set (Vector C.V)} (h : Saturated S) : Saturated (C.vector ⁻¹' S) :=
  fun _ hx y hy he => h _ hx _ ((C.vector_std y).mpr hy) (C.vector_support he)

def parts (u : W) (Q : Set (RealSpace (a+m))) := faces (C.vector ⁻¹' C.sheet u Q)

theorem parts_eq {Q : Set (RealSpace (a+m))} (h : C.Respects Q) (u : W) :
    unionFaces (C.parts u Q) = C.vector ⁻¹' C.sheet u Q :=
  (C.vector_saturated (C.sheet_saturated h u)).faces_eq
    (fun x hx => (C.vector_std x).mp (C.sub (C.sheet_sub u Q hx)))

theorem parts_in {Q : Set (RealSpace (a+m))} (h : C.Respects Q) (u : W) {x : RealSpace C.dim}
    (hx : x ∈ unionFaces (C.parts u Q)) : C.vector x ∈ C.shape := by
  rw [C.parts_eq h u] at hx
  exact C.sheet_sub u Q hx

theorem parts_iff {Q : Set (RealSpace (a+m))} (h : C.Respects Q) (u : W)
    {x : RealSpace C.dim} (hx : C.vector x ∈ C.shape) (t : W) :
    x ∈ unionFaces (C.parts u Q) ↔ C.total (t,⟨C.vector x,hx⟩) ∈ Q := by
  rw [C.parts_eq h u]
  exact C.sheet_mem h u (t,⟨C.vector x,hx⟩)

theorem parts_mono {Q R : Set (RealSpace (a+m))} (h : Q ⊆ R) (u : W) :
    C.parts u Q ⊆ C.parts u R := by
  rintro F ⟨x,⟨hx,h'⟩,he⟩
  exact ⟨x,⟨hx,h h'⟩,he⟩

end Chart


end SharpPeriods.Triangulating
