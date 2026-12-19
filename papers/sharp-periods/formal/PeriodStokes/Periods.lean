module

public import PeriodStokes.Pairing
public import PeriodTriangulation.Periods

@[expose] public section

/-!
# Periods of relative differential forms
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Stokes

open SharpLN.LN Set MeasureTheory Cycles Volumes Filter
open scoped Topology

open Chains Transport Triangulating Boxes

variable {a b m N r : ℕ} {X : Type} [TopologicalSpace X]

/-- Semialgebraic family and coefficient descriptions, with
fiberwise relative differential identities. -/
structure Differential (a : ℕ) (X : Type) [TopologicalSpace X] (N : ℕ) where
  bundle : Bundle (RealSpace a) X
  ambient : ℕ
  dimension : ℕ
  size : a+ambient ≤ N
  degree : dimension ≤ N
  frame : Frame X ambient
  locus : Signs (frame.incidence bundle.locus) N
  boundary : Signs (frame.incidence bundle.boundary) N
  valid : Set (RealSpace a)
  guard : Signs valid N
  closed : ∀ t ∈ valid, IsClosed (relativePart bundle t)
  top : RealSpace (a+ambient) → Form dimension ambient ℂ
  lower : RealSpace (a+ambient) → Form dimension.pred ambient ℂ
  regular : Regular frame valid bundle.locus top N
  relative : dimension ≠ 0 → Regular frame valid (boundaryOn bundle) lower N
  identities : ∀ t ∈ valid, ClosedPair (relativePart bundle t) (frame.fiber bundle t)
    (fun y => top (Fin.append t y)) (fun y => lower (Fin.append t y))

namespace Differential

variable (A : Differential a X N)

def pairing : Pairing a X where
  bundle := A.bundle
  dimension := A.dimension
  value t := by
    classical
    exact if ht : t ∈ A.valid then
      (integration_pairing A.locus A.boundary (A.closed t ht) (A.identities t ht)).choose else 0

theorem evaluates {t : RealSpace a} (ht : t ∈ A.valid) :
    Evaluates (relativePart A.bundle t) (A.frame.fiber A.bundle t)
      (fun y => A.top (Fin.append t y)) (fun y => A.lower (Fin.append t y)) (A.pairing.value t) := by
  simp only [pairing,dite_eq_left ht]
  exact (integration_pairing A.locus A.boundary (A.closed t ht) (A.identities t ht)).choose_spec.1

def input : Input A.pairing N where
  ambient := A.ambient
  size := A.size
  dimension := A.degree
  frame := A.frame
  locus := A.locus
  boundary := A.boundary
  valid := A.valid
  guard := A.guard
  closed := A.closed
  top := A.top
  lower := A.lower
  regular := A.regular
  relative := A.relative
  computes _ ht := A.evaluates ht

end Differential

def Given : DataClass := fun {_ a _ N _} Z =>
  ∃ A : Differential a Z.Space N, Z.pairing = A.pairing ∧ ∀ y ∈ Z.domain, suffix y ∈ A.valid

theorem Given.embedded {Z : Branch b a m N r} (h : Given Z) : Embedded Z := by
  obtain ⟨A,he,hA⟩ := h
  unfold Embedded
  rw [he]
  exact ⟨A.input,hA⟩

theorem periods {P : ℕ → ℕ} (hp : Primrec P) (hm : Monotone P) (hP : IntegralBound P) :
    Conclusion Given (format P) :=
  conclusion (format_primrec hp) (format_mono hm) (format_large P) (fun _ _ _ _ _ _ h => h.embedded.price hP)

def Claims : Prop :=
  ∀ W, Primrec W → Monotone W → WeightedBound W → Conclusion Given (format (integralPrice W))

theorem periods_verified : Claims :=
  fun _ hp hm h => periods (integralPrice_primrec hp) (integralPrice_mono hm) h.integral

end SharpPeriods.Stokes
