module

public import PeriodForms.Tree
public import PeriodForms.Rational
public import PeriodForms.Tangents

@[expose] public section

/-!
# The period bound for rational chart lists with polynomial test trees
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Forms

open scoped BigOperators

open SharpLN.LN SharpPeriods.Boxes SharpPeriods.Cycles SharpPeriods.Stokes Set Triangulating Transport Chains Volumes Counts

variable {a N : ℕ} {X : Type} [TopologicalSpace X]

structure RationalList (a : ℕ) (X : Type) [TopologicalSpace X] (N : ℕ) where
  bundle : Bundle (RealSpace a) X
  ambient : ℕ
  dimension : ℕ
  parameters : a ≤ N
  arity : ambient ≤ N
  degree : dimension ≤ N
  frame : Frame X ambient
  locus : TemplateBound (frame.incidence bundle.locus) N
  boundary : TemplateBound (frame.incidence bundle.boundary) N
  top : ListForm (a+ambient) dimension ambient N
  lower : ListForm (a+ambient) dimension.pred ambient N
  used : Set (RealSpace a)
  closed : ∀ t ∈ used, IsClosed (relativePart bundle t)
  identities : ∀ t ∈ used, Identities (frame.map '' bundle.locus t) (frame.map '' boundaryOn bundle t)
    (top.charts.fiber t) (lower.charts.fiber t)

attribute [local irreducible] upper periodFormat

def RationalList.family (A : RationalList a X N) : RationalFamily a X (upper 2 N) where
  bundle := A.bundle
  ambient := A.ambient
  dimension := A.dimension
  size := ((Nat.add_le_add_left (Nat.le_succ _) _).trans (Templates.treeArity A.parameters A.arity)).trans
    (up (by decide))
  degree := A.degree.trans (ascend _ _)
  frame := A.frame
  locus := signs_tree A.locus
  boundary := signs_tree A.boundary
  top := A.top.charts
  lower := A.lower.charts
  upperBound := A.top.bounded.mono (up (by decide))
  lowerBound _ := A.lower.bounded.mono (up (by decide))
  used := A.used
  closed := A.closed
  identities := A.identities

def Listed : DataClass := fun {_ a _ N _} Z => ∃ A : RationalList a Z.Space N,
  Z.pairing = A.family.pairing ∧ ∀ y ∈ Z.domain, suffix y ∈ A.used

theorem Listed.rational {b m r : ℕ} {Z : Branch b a m N r} (h : Listed Z) : Rational 2 Z := by
  obtain ⟨A,he,hA⟩ := h
  exact ⟨A.family,he,hA⟩

theorem listed {K : ℕ → ℕ} (hp : Primrec K) (hm : Monotone K)
    (hk : ∀ n, upper 509 n ≤ K n) : Conclusion Listed K := by
  exact conclusion hp hm (rational (q := 2) hp hm hk).2.2.1
    (fun _ _ _ N _ _ h => Elementary.price_enlarge (rational_price h.rational) (hk N))

def ListClaims : Prop := Conclusion Listed periodFormat ∧ Conclusion Listed (upper 509)

theorem lists_verified : ListClaims :=
  ⟨listed periodFormat_primrec periodFormat_mono (fun n => Counts.budget (by omega : 509 ≤ 2^20+n)),
   listed (upper_pr _) (upper_mono _) (fun _ => le_rfl)⟩

end SharpPeriods.Forms
