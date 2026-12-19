module

public import PeriodStokes.Lift

@[expose] public section

/-!
# Semialgebraic maps to and from the core of a fiber
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Stokes

open SharpLN.LN Set MeasureTheory Cycles Volumes Filter
open scoped Topology

open Description Chains Transport Transport.Flags Boxes

variable {α : Type} [Fintype α] {k : ℕ}

theorem core_described [PartialOrder α] (D : Set α) {u : RealSpace k → Vector α} (hu : Tuple u) :
    Described (fun z => u z ∈ core D) := by
  have hn (i : α) : Described (fun z => u z i ≠ 0) := ((hu i).eqv (Poly.const 0)).neg
  exact (std_described hu).both
    ((Described.all (fun i => Described.all (fun j =>
      (hn i).imp ((hn j).imp (Described.const (i ≤ j ∨ j ≤ i)))))).both
      (Described.all (fun i => (hn i).imp (Described.const (i ∈ D)))))

theorem blend_tuple {u : RealSpace k → Vector (Face α)} (hu : Tuple u) : Tuple (blend ∘ u) := by
  intro i
  simp only [Function.comp_apply,blend_apply]
  exact Poly.sum (fun F => (hu F).mul (Poly.const _))

namespace Core

variable {a m N n : ℕ} {X : Type} [TopologicalSpace X] {B : Bundle (RealSpace a) X}
  {W : Set (RealSpace a)} {T : Triangulation B W} (R : T.Realization m N)
  (t : RealSpace a) (ht : t ∈ W)

def incidence (x : Vector (Face (Fin T.vertices))) (y : RealSpace m) : Prop :=
  x ∈ T.K ∧ Fin.append (Fin.append t (blend x)) y ∈ mapGraph (box W R.source) R.map

theorem described : Relation (incidence R t) := by
  intro k u v hu hv
  have hc : Tuple (fun _ : RealSpace k => t) := fun i => Poly.const (t i)
  have hg : Described (fun z => z ∈ mapGraph (box W R.source) R.map) := ⟨N,R.graph⟩
  exact (core_described _ hu).both (hg.pull ((hc.append (blend_tuple hu)).append hv))

theorem value (x : T.K) : R.map (Fin.append t (blend x.val)) = R.toAmbient t ht x :=
  R.agrees t ht (underlying (coreMap T.domain T.boundary) x)

theorem incidence_iff (x : T.K) (y : RealSpace m) : incidence R t x.val y ↔ y = R.toAmbient t ht x := by
  have hx := R.contains (blend_maps T.domain (core_subset _ x.2))
  simp only [incidence,mem_mapGraph,mem_box,x.2,ht,hx,true_and,value R t ht]

theorem defined_forward {σ : Simp T.K n} (h : σ ∈ piecesAt (incl T.K) n) :
    (underlying (T.inFiber t ht)).comp σ ∈ piecesAt (R.ambient t) n :=
  Defined.along h (described R t) (fun x y => incidence_iff R t ht (σ x) y)

theorem defined_inverse (hi : Function.Injective (R.toAmbient t ht))
    {σ : Simp T.K n} (h : (underlying (T.inFiber t ht)).comp σ ∈ piecesAt (R.ambient t) n) :
    σ ∈ piecesAt (incl T.K) n := by
  let P := fun y x => incidence R t x y
  have hp : Relation P := fun hy hx => described R t hx hy
  refine Defined.along h hp (fun x y => ?_)
  change incidence R t y (R.toAmbient t ht (σ x)) ↔ y = (σ x).val
  constructor
  · intro hh
    have he := (incidence_iff R t ht ⟨y,hh.1⟩ _).mp hh
    exact congrArg Subtype.val (hi he.symm)
  · rintro rfl
    exact (incidence_iff R t ht _ _).mpr rfl

end Core

end SharpPeriods.Stokes
