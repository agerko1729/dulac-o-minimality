module

public import PeriodForms.Shape
public import PeriodTriangulation.Input

@[expose] public section

/-!
# Separate the slots with pole-free sections from the slots used for integration
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Forms

open scoped BigOperators

open SharpLN.LN SharpPeriods.Boxes SharpPeriods.Cycles Set Triangulating Transport Chains Volumes

variable {a m N d n : ℕ} {X : Type} [TopologicalSpace X] {W : Set (RealSpace a)}

structure Selected (L : Pairing a X) (N : ℕ) where
  ambient : ℕ
  size : a+ambient ≤ N
  dimension : L.dimension ≤ N
  frame : Frame X ambient
  locus : Signs (frame.incidence L.bundle.locus) N
  boundary : Signs (frame.incidence L.bundle.boundary) N
  valid : Set (RealSpace a)
  guard : Signs valid N
  used : Set (RealSpace a)
  included : used ⊆ valid
  closed : ∀ t ∈ used, IsClosed {x : L.bundle.space t | x.val ∈ L.bundle.boundary t}
  top : RealSpace (a+ambient) → Form L.dimension ambient ℂ
  lower : RealSpace (a+ambient) → Form L.dimension.pred ambient ℂ
  regular : Regular frame valid L.bundle.locus top N
  relative : L.dimension ≠ 0 → Regular frame valid (boundaryOn L.bundle) lower N
  computes : ∀ t ∈ used, Evaluates {x : L.bundle.space t | x.val ∈ L.bundle.boundary t}
    (frame.fiber L.bundle t) (fun y => top (Fin.append t y)) (fun y => lower (Fin.append t y)) (L.value t)

namespace Selected

variable {L : Pairing a X} (A : Selected L N)

def onChart (hU : W ⊆ A.valid) (hd : N ≤ d) (T : Triangulation L.bundle W)
    (hv : T.vertices ≤ d) (R : T.Realization A.ambient d) (he : R.coordinates = A.frame.map) :
    Shape L W d where
  chart := T
  vertices := hv
  dimension := A.dimension.trans hd
  ambient := A.ambient
  ambient_le := (Nat.le_add_left _ _).trans (A.size.trans hd)
  realization := R
  top := A.top
  lower := A.lower
  regular := (A.regular.ordinary he hU).mono hd
  relative h := ((A.relative h).relative he hU).mono hd

theorem evaluation (hU : W ⊆ A.valid) (hd : N ≤ d) (T : Triangulation L.bundle W)
    (hv : T.vertices ≤ d) (R : T.Realization A.ambient d) (he : R.coordinates = A.frame.map) :
    (A.onChart hU hd T hv R he).Evaluated A.used := by
  intro t ht hu
  apply R.evaluates_of_fiber t ht
  unfold Triangulation.Realization.ambient
  rw [he]
  exact A.computes t hu

end Selected

end SharpPeriods.Forms
