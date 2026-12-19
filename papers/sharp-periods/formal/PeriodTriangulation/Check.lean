module

public import PeriodTriangulation.Extend

@[expose] public section

/-!
# An implicit graph test for the upper chart

Apply the inverse tilt to the proposed output.
Check the graph of the base chart and one
cross product equation between successive heights.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Triangulating

open SharpLN.LN Set MeasureTheory Boxes Cycles Cycles.Size
open Volumes hiding Fits
open Cycles.Transport.Flags Cycles.Chains
open scoped Classical

namespace Extension

variable {a m d N j : ℕ} {s : Finset (RPoly (a+(m+1)))} {W : Set (RealSpace a)}
  {C : Chart W m} {c : Sheet m s d} (E : Extension C c) (G : C.Description N j)

def checkHeight (t : RealSpace a) (x : Vector (Node (Face C.V) c.order)) (y : RealSpace (m+1)) : Prop :=
  ∃ h : Fin.append t (c.axis.low y) ∈ c.base,
    E.heights.plan E.point C.down x (c.axis.high y) (fun i => c.heights.val i ⟨_,h⟩)

def check (t : RealSpace a) (x : Vector (Node (Face C.V) c.order)) (y : RealSpace (m+1)) : Prop :=
  x ∈ E.shape ∧ G.test t (blend (rowSum x)) (c.axis.low y) ∧ E.checkHeight t x y

theorem check_lower (t : W) (x : E.shape) (y : RealSpace (m+1)) :
    G.test t.val (blend (rowSum x.val)) (c.axis.low y) ↔ C.map (E.transform (t,x)).1 = c.axis.low y := by
  let z := (E.transform (t,x)).1
  have he : z.2.val = blend (rowSum x.val) := E.lower (t,x)
  rw [← he,G.computes]
  exact ⟨fun ⟨_,h⟩ => h,fun h => ⟨z.2.property,h⟩⟩

theorem check_upper (t : W) (x : E.shape) (y : RealSpace (m+1))
    (he : C.map (E.transform (t,x)).1 = c.axis.low y) :
    E.checkHeight t.val x.val y ↔ c.axis.high y = (E.transform (t,x)).2.val := by
  let z := E.coordinates (E.transform (t,x)).1
  have hz : z.val = Fin.append t.val (c.axis.low y) := by
    change Fin.append t.val (C.map _) = _
    rw [he]
  have h := E.heights.stack_plan E.point C.down C.sub E.aligned (t,x) (c.axis.high y)
  change E.heights.plan E.point C.down x.val (c.axis.high y) (fun i => c.heights.val i z) ↔ _ at h
  unfold checkHeight
  rw [← hz]
  exact ⟨fun ⟨_,h'⟩ => h.mp h',fun h' => ⟨z.2,h.mpr h'⟩⟩

theorem computes (t : W) (x : Vector (Node (Face C.V) c.order)) (y : RealSpace (m+1)) :
    E.check G t.val x y ↔ ∃ hx : x ∈ E.shape, E.run (t,⟨x,hx⟩) = y := by
  constructor
  · rintro ⟨hx,h₁,h₂⟩
    let z : E.shape := ⟨x,hx⟩
    have hl := (E.check_lower G t z y).mp h₁
    have hu := (E.check_upper t z y hl).mp h₂
    refine ⟨hx,?_⟩
    change E.run (t,z) = y
    rw [run,hl,← hu,c.axis.tilt_inverse]
  · rintro ⟨hx,rfl⟩
    let z : E.shape := ⟨x,hx⟩
    have hl := (E.low (t,z)).symm
    exact ⟨hx,(E.check_lower G t z _).mpr hl,(E.check_upper t z _ hl).mpr (E.high (t,z))⟩

end Extension


end SharpPeriods.Triangulating
