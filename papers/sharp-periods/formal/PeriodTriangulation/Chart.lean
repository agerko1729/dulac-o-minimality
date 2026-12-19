module

public import PeriodTriangulation.Shape
public import PeriodTriangulation.Tilt

@[expose] public section

/-!
# Families of embeddings containing a cube

Only covering the cube is needed in the induction.
Allowing larger images avoids repeated trimming of
the cylinders. Keep the graph test independent of
the restriction on the parameter.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Triangulating

open SharpLN.LN Set MeasureTheory Boxes Cycles Cycles.Size
open Volumes hiding Fits
open Cycles.Transport.Flags Cycles.Chains
open scoped Classical

variable {a m N j : ℕ} {W : Set (RealSpace a)}

/-- A jointly continuous family of embeddings from a
fixed compact simplicial complex. -/
structure Chart (W : Set (RealSpace a)) (m : ℕ) where
  V : Type
  [finite : Fintype V]
  shape : Set (Vector V)
  sub : shape ⊆ std V
  down : Downward shape
  map : W × shape → RealSpace m
  continuous : Continuous map
  inj : ∀ x y, x.1 = y.1 → map x = map y → x = y
  covers : ∀ w y, y ∈ cube m → ∃ x, map (w,x) = y

attribute [instance] Chart.finite

namespace Chart

variable (C : Chart W m)

def total (x : W × C.shape) := Fin.append x.1.val (C.map x)

theorem total_continuous : Continuous C.total := by
  apply continuous_pi
  intro i
  induction i using Fin.addCases with
  | left i =>
    simp only [total,Fin.append_left]
    exact (continuous_apply i).comp (continuous_subtype_val.comp continuous_fst)
  | right i =>
    simp only [total,Fin.append_right]
    exact (continuous_apply i).comp C.continuous

def Respects (Q : Set (RealSpace (a+m))) : Prop :=
  ∀ x y, support x.2.val = support y.2.val → (C.total x ∈ Q ↔ C.total y ∈ Q)

theorem respect {s : Finset (RPoly (a+m))} {Q : Set (RealSpace (a+m))}
    (h : ∀ p ∈ s, C.Respects {z | 0 < MvPolynomial.eval z p}) (hQ : Decides s Q) : C.Respects Q :=
  fun x y he => hQ _ _ (fun p hp => h p hp x y he)

def sheet (u : W) (Q : Set (RealSpace (a+m))) : Set (Vector C.V) :=
  {x | ∃ h : x ∈ C.shape, C.total (u,⟨x,h⟩) ∈ Q}

theorem sheet_sub (u : W) (Q : Set (RealSpace (a+m))) : C.sheet u Q ⊆ C.shape :=
  fun _ ⟨h,_⟩ => h

theorem sheet_mem {Q : Set (RealSpace (a+m))} (h : C.Respects Q) (u : W) (x : W × C.shape) :
    x.2.val ∈ C.sheet u Q ↔ C.total x ∈ Q :=
  ⟨fun ⟨_,h'⟩ => (h (u,x.2) x rfl).mp h',fun h' => ⟨x.2.2,(h (u,x.2) x rfl).mpr h'⟩⟩

theorem sheet_saturated {Q : Set (RealSpace (a+m))} (h : C.Respects Q) (u : W) :
    Saturated (C.sheet u Q) := by
  rintro x ⟨hx,h'⟩ y hy he
  have hy' := C.down x hx y hy he.subset
  exact ⟨hy',(h (u,⟨x,hx⟩) (u,⟨y,hy'⟩) he.symm).mp h'⟩

theorem sheet_faces {Q : Set (RealSpace (a+m))} (h : C.Respects Q) (u : W) :
    unionFaces (faces (C.sheet u Q)) = C.sheet u Q :=
  (C.sheet_saturated h u).faces_eq ((C.sheet_sub _ _).trans C.sub)

abbrev dim := Fintype.card C.V

/-- The extension of the graph relation is tested on
the full coordinate space. It computes the graph
exactly above each parameter in the piece. -/
structure Description (N j : ℕ) where
  size : Fits N j C.dim
  test : RealSpace a → Vector C.V → RealSpace m → Prop
  computes : ∀ (u : W) z y, test u.val z y ↔ ∃ hz : z ∈ C.shape, C.map (u,⟨z,hz⟩) = y
  cost : ∀ {n : ℕ} {t : RealSpace n → RealSpace a} {x : RealSpace n → Vector C.V}
    {y : RealSpace n → RealSpace m}, PolyMap t 1 → (∀ i, Rep (fun z => x z i) 1) → PolyMap y 1 →
    Low N j (fun z => test (t z) (x z) (y z))

def Description.widen {C : Chart W m} (D : C.Description N j) {ℓ : ℕ} (h : j ≤ ℓ) :
    C.Description N ℓ := ⟨D.size.widen h,D.test,D.computes,fun ht hx hy => (D.cost ht hx hy).widen h⟩

end Chart


end SharpPeriods.Triangulating
