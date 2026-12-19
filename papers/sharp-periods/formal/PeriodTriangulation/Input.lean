module

public import PeriodTriangulation.Hardt
public import PeriodCycles.Fiber

@[expose] public section

/-!
# Fiberwise regular forms and the integration pairing

The coefficient tests need only hold on the loci
where the forms are evaluated. The pairing is
specified on the actual relative homology of each
fiber, independently of the triangulation.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Triangulating

open SharpLN.LN Set MeasureTheory Boxes Cycles Cycles.Size
open Volumes hiding Fits
open Cycles.Transport.Flags Cycles.Chains
open scoped Classical

open Transport CategoryTheory

variable {a m N d n : ℕ} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {F : Frame X m} {U W : Set (RealSpace a)} {B : Bundle (RealSpace a) X}

theorem maps_relative {A : Set X} {Z : Set Y} (f : pair A ⟶ pair Z) : MapsTo (underlying f) A Z := by
  intro x hx
  let y : Z := f.hom.left (⟨x,hx⟩ : A)
  have he : y.val = underlying f x :=
    congrArg (fun g : TopCat.of A ⟶ TopCat.of Y => g (⟨x,hx⟩ : A)) f.hom.w
  exact he ▸ y.2

def boundaryOn (B : Bundle (RealSpace a) X) (t : RealSpace a) := B.locus t ∩ B.boundary t

def Frame.fiber (F : Frame X m) (B : Bundle (RealSpace a) X) (t : RealSpace a) : C(B.space t,RealSpace m) :=
  F.map.comp (incl _)

structure Regular (F : Frame X m) (U : Set (RealSpace a)) (S : RealSpace a → Set X)
    (ω : RealSpace (a+m) → Form n m ℂ) (N : ℕ) : Prop where
  continuous : ∀ t ∈ U, ContinuousOn (fun y => ω (Fin.append t y)) (F.map '' S t)
  coefficients : ∀ i, ∃ Q, Signs (mapGraph Q (Cycles.coefficients ω (coord i))) N ∧
    ∀ t ∈ U, ∀ x ∈ S t, Fin.append t (F.map x) ∈ Q

namespace Regular

variable {S : RealSpace a → Set X} {ω : RealSpace (a+m) → Form n m ℂ}
  {T : Triangulation B W} {R : T.Realization m d} {K : Set T.K}

theorem restrict (h : Regular F U S ω N) (hr : R.coordinates = F.map) (hU : W ⊆ U)
    (hK : ∀ t ht, ∀ x ∈ K, (underlying (T.inFiber t ht) x).val ∈ S t) : R.Regular K ω N := by
  have hm (t) (ht : t ∈ W) : R.image K t ht ⊆ F.map '' S t := by
    rintro _ ⟨x,hx,rfl⟩
    refine ⟨_,hK t ht x hx,?_⟩
    unfold Triangulation.Realization.toAmbient
    rw [hr]
    rfl
  refine ⟨fun t ht => (h.continuous t (hU ht)).mono (hm t ht),fun i => ?_⟩
  obtain ⟨Q,hQ,hv⟩ := h.coefficients i
  refine ⟨Q,hQ,fun t ht y hy => ?_⟩
  obtain ⟨x,hx,rfl⟩ := hm t ht hy
  exact hv t (hU ht) x hx

theorem ordinary (h : Regular F U B.locus ω N) (hr : R.coordinates = F.map) (hU : W ⊆ U) :
    R.Regular univ ω N := h.restrict hr hU (fun t ht x _ => (underlying (T.inFiber t ht) x).2)

theorem relative (h : Regular F U (boundaryOn B) ω N) (hr : R.coordinates = F.map) (hU : W ⊆ U) :
    R.Regular (part T.K T.Z) ω N :=
  h.restrict hr hU (fun t ht x hx => ⟨(underlying (T.inFiber t ht) x).2,maps_relative (T.inFiber t ht) hx⟩)

end Regular

/-- Data independent of a chart, a subdivision of the
slots, and any representative of the transported class. -/
structure Input (L : Pairing a X) (N : ℕ) where
  ambient : ℕ
  size : a+ambient ≤ N
  dimension : L.dimension ≤ N
  frame : Frame X ambient
  locus : Signs (frame.incidence L.bundle.locus) N
  boundary : Signs (frame.incidence L.bundle.boundary) N
  valid : Set (RealSpace a)
  guard : Signs valid N
  closed : ∀ t ∈ valid, IsClosed {x : L.bundle.space t | x.val ∈ L.bundle.boundary t}
  top : RealSpace (a+ambient) → Form L.dimension ambient ℂ
  lower : RealSpace (a+ambient) → Form L.dimension.pred ambient ℂ
  regular : Regular frame valid L.bundle.locus top N
  relative : L.dimension ≠ 0 → Regular frame valid (boundaryOn L.bundle) lower N
  computes : ∀ t ∈ valid, Evaluates {x : L.bundle.space t | x.val ∈ L.bundle.boundary t}
    (frame.fiber L.bundle t) (fun y => top (Fin.append t y)) (fun y => lower (Fin.append t y)) (L.value t)

namespace Input

variable {L : Pairing a X} (A : Input L N)

def onChart (hU : W ⊆ A.valid) (hd : N ≤ d) (T : Triangulation L.bundle W)
    (hv : T.vertices ≤ d) (R : T.Realization A.ambient d) (he : R.coordinates = A.frame.map) :
    Presentation L W d where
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
  computes t ht := R.evaluates_of_fiber t ht (by
    unfold Triangulation.Realization.ambient
    rw [he]
    exact A.computes t (hU ht))

end Input


end SharpPeriods.Triangulating
