module

public import PeriodIntrinsic.Represent
public import PeriodForms.Relative
public import PeriodStokes.Periods

@[expose] public section

/-!
# A transported period from a family of regular sections
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Intrinsic

open scoped BigOperators

open SharpLN.LN SharpPeriods.Boxes SharpPeriods.Cycles Set Triangulating Transport Chains Stokes Volumes

variable {a n m N : ℕ} {X : Type} [TopologicalSpace X]

/-- Gluing is carried out on each fiber separately. -/
def Atlas.form (A : Atlas a n m) (F : Frame X m) (S : RealSpace a → Set X) (z : RealSpace (a+m)) :=
  A.sectionAt (initial z) (F.map '' S (initial z)) (suffix z)

theorem Atlas.form_eq (A : Atlas a n m) (F : Frame X m) (S : RealSpace a → Set X) (t : RealSpace a) :
    (fun y => A.form F S (Fin.append t y)) = A.sectionAt t (F.map '' S t) := by
  simp only [form,initial_append,suffix_append]

/-- Fiberwise data on just the slots at which the family will be used. -/
structure Sections (a : ℕ) (X : Type) [TopologicalSpace X] where
  bundle : Bundle (RealSpace a) X
  ambient : ℕ
  dimension : ℕ
  frame : Frame X ambient
  top : Atlas a dimension ambient
  lower : Atlas a dimension.pred ambient
  used : Set (RealSpace a)
  closed : ∀ t ∈ used, IsClosed (relativePart bundle t)
  equations : ∀ t ∈ used, top.Relative lower t (frame.map '' bundle.locus t) (frame.map '' boundaryOn bundle t)

namespace Sections

variable (A : Sections a X)

def upper := A.top.form A.frame A.bundle.locus

def correction := A.lower.form A.frame (boundaryOn A.bundle)

theorem pair {t : RealSpace a} (ht : t ∈ A.used) :
    ClosedPair (relativePart A.bundle t) (A.frame.fiber A.bundle t)
      (fun y => A.upper (Fin.append t y)) (fun y => A.correction (Fin.append t y)) := by
  have h := A.equations t ht
  rw [← Forms.range_fiber,← Forms.boundary_fiber] at h
  unfold upper correction
  rw [Atlas.form_eq,Atlas.form_eq,← Forms.range_fiber,← Forms.boundary_fiber]
  exact h.pair

structure Semi : Prop where
  signs : ∃ d, Signs (A.frame.incidence A.bundle.locus) d ∧ Signs (A.frame.incidence A.bundle.boundary) d

theorem existence (h : A.Semi) {t : RealSpace a} (ht : t ∈ A.used) :
    ∃! P, Evaluates (relativePart A.bundle t) (A.frame.fiber A.bundle t)
      (fun y => A.upper (Fin.append t y)) (fun y => A.correction (Fin.append t y)) P := by
  obtain ⟨_,hs,hz⟩ := h.signs
  exact integration_pairing hs hz (A.closed t ht) (A.pair ht)

def pairing : Pairing a X where
  bundle := A.bundle
  dimension := A.dimension
  value t := by
    classical
    exact if h : A.Semi ∧ t ∈ A.used then (A.existence h.1 h.2).choose else 0

theorem evaluates (h : A.Semi) {t : RealSpace a} (ht : t ∈ A.used) :
    Evaluates (relativePart A.bundle t) (A.frame.fiber A.bundle t)
      (fun y => A.upper (Fin.append t y)) (fun y => A.correction (Fin.append t y)) (A.pairing.value t) := by
  simp only [pairing,dite_eq_left (And.intro h ht)]
  exact (A.existence h ht).choose_spec.1

end Sections

end SharpPeriods.Intrinsic
