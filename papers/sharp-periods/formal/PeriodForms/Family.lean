module

public import PeriodForms.Relative
public import PeriodStokes.Periods

@[expose] public section

/-!
# A rational description of a family of closed relative forms
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Forms

open scoped BigOperators

open SharpLN.LN SharpPeriods.Boxes SharpPeriods.Cycles SharpPeriods.Stokes Set Triangulating Transport Chains Volumes

variable {a d : ℕ} {X : Type} [TopologicalSpace X]

structure RationalFamily (a : ℕ) (X : Type) [TopologicalSpace X] (d : ℕ) where
  bundle : Bundle (RealSpace a) X
  ambient : ℕ
  dimension : ℕ
  size : a+ambient ≤ d
  degree : dimension ≤ d
  frame : Frame X ambient
  locus : Signs (frame.incidence bundle.locus) d
  boundary : Signs (frame.incidence bundle.boundary) d
  top : Charts (a+ambient) dimension ambient
  lower : Charts (a+ambient) dimension.pred ambient
  upperBound : top.Bounded d
  lowerBound : dimension ≠ 0 → lower.Bounded d
  used : Set (RealSpace a)
  closed : ∀ t ∈ used, IsClosed (relativePart bundle t)
  identities : ∀ t ∈ used,
    Identities (frame.map '' bundle.locus t) (frame.map '' boundaryOn bundle t) (top.fiber t) (lower.fiber t)

namespace RationalFamily

variable (A : RationalFamily a X d)

theorem pair {t : RealSpace a} (ht : t ∈ A.used) :
    ClosedPair (relativePart A.bundle t) (A.frame.fiber A.bundle t)
      (fun y => A.top.blended (Fin.append t y)) (fun y => A.lower.blended (Fin.append t y)) := by
  have h := (A.identities t ht).cocycle (A.upperBound.regular.fiber t)
    (fun hn => (A.lowerBound hn).regular.fiber t)
  rw [← range_fiber,← boundary_fiber] at h
  exact h.pair

def pairing : Pairing a X where
  bundle := A.bundle
  dimension := A.dimension
  value t := by
    classical
    exact if ht : t ∈ A.used then
      (integration_pairing A.locus A.boundary (A.closed t ht) (A.pair ht)).choose else 0

theorem evaluates {t : RealSpace a} (ht : t ∈ A.used) :
    Evaluates (relativePart A.bundle t) (A.frame.fiber A.bundle t)
      (fun y => A.top.blended (Fin.append t y)) (fun y => A.lower.blended (Fin.append t y)) (A.pairing.value t) := by
  simp only [pairing,dite_eq_left ht]
  exact (integration_pairing A.locus A.boundary (A.closed t ht) (A.pair ht)).choose_spec.1

def valid : Set (RealSpace a) :=
  {t | t ∈ A.top.valid A.frame A.bundle.locus ∧
    (A.dimension ≠ 0 → t ∈ A.lower.valid A.frame (boundaryOn A.bundle))}

theorem included : A.used ⊆ A.valid :=
  fun t ht => ⟨(A.identities t ht).cover,(A.identities t ht).lowerCover⟩

end RationalFamily

end SharpPeriods.Forms
