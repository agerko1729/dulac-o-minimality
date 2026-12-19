module

public import PeriodVolumes.Logic
public import PeriodDomains.Formulas
public import Mathlib.Topology.Algebra.MvPolynomial

@[expose] public section

/-!
# Boolean sign conditions, including degenerate fibers

Allow both a polynomial and its negative as strict tests. A zero
literal is then the simultaneous failure of both tests. This
allows tests that vanish identically in exceptional fibers.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Volumes

open SharpLN.LN Set MeasureTheory Boxes MvPolynomial

variable {k n D : ℕ} {s t : Finset (RPoly n)} {Q : Set (RealSpace n)}

def Agrees (s : Finset (RPoly n)) (x y : RealSpace n) : Prop :=
  ∀ p ∈ s, (0 < eval x p ↔ 0 < eval y p)

def Decides (s : Finset (RPoly n)) (Q : Set (RealSpace n)) : Prop :=
  ∀ x y, Agrees s x y → (x ∈ Q ↔ y ∈ Q)

theorem Decides.mono (h : Decides s Q) (he : s ⊆ t) : Decides t Q :=
  fun x y hxy => h x y (fun p hp => hxy p (he hp))

theorem Decides.empty (h : Decides ∅ Q) : Q = ∅ ∨ Q = univ := by
  rcases Q.eq_empty_or_nonempty with he | ⟨x,hx⟩
  · exact .inl he
  · exact .inr (eq_univ_of_forall fun y => (h x y (by simp [Agrees])).mp hx)

def strictTest (p : RPoly n) := {x | 0 < eval x p}

def saturation (s : Finset (RPoly n)) (Q : Set (RealSpace n)) :=
  {x | ∃ y ∈ Q, Agrees s x y}

theorem saturation_decides (s : Finset (RPoly n)) (Q : Set (RealSpace n)) :
    Decides s (saturation s Q) := by
  intro x y h
  constructor
  · rintro ⟨z,hz,hxz⟩
    exact ⟨z,hz,fun p hp => (h p hp).symm.trans (hxz p hp)⟩
  · rintro ⟨z,hz,hyz⟩
    exact ⟨z,hz,fun p hp => (h p hp).trans (hyz p hp)⟩

theorem Decides.split {p : RPoly n} (h : Decides (insert p s) Q) :
    Q = (strictTest p ∩ saturation s (Q ∩ strictTest p)) ∪
      (saturation s (Q \ strictTest p) \ strictTest p) := by
  ext x
  constructor
  · intro hx
    by_cases hy : x ∈ strictTest p
    · exact .inl ⟨hy,x,⟨hx,hy⟩,fun _ _ => Iff.rfl⟩
    · exact .inr ⟨⟨x,⟨hx,hy⟩,fun _ _ => Iff.rfl⟩,hy⟩
  · rintro (⟨hx,y,⟨hy,hp⟩,hs⟩ | ⟨⟨y,⟨hy,hp⟩,hs⟩,hx⟩)
    · refine (h x y ?_).mpr hy
      intro q hq
      rcases Finset.mem_insert.mp hq with rfl | hq
      · exact iff_of_true hx hp
      · exact hs _ hq
    · refine (h x y ?_).mpr hy
      intro q hq
      rcases Finset.mem_insert.mp hq with rfl | hq
      · exact iff_of_false hx hp
      · exact hs _ hq

theorem measurable_strict (p : RPoly n) : MeasurableSet (strictTest p) :=
  (isOpen_lt continuous_const (MvPolynomial.continuous_eval p)).measurableSet

theorem Decides.measurable (h : Decides s Q) : MeasurableSet Q := by
  classical
  induction s using Finset.induction_on generalizing Q with
  | empty => rcases h.empty with rfl | rfl <;> simp
  | @insert p s hp ih =>
    rw [h.split]
    exact ((measurable_strict p).inter (ih (saturation_decides _ _))).union
      ((ih (saturation_decides _ _)).diff (measurable_strict p))

def doubled (s : Finset (RPoly n)) := s ∪ s.image Neg.neg

theorem doubled_card (s : Finset (RPoly n)) : (doubled s).card ≤ 2*s.card :=
  (Finset.card_union_le ..).trans (by have := Finset.card_image_le (s := s) (f := Neg.neg); omega)

theorem doubled_degree (h : ∀ p ∈ s, p.totalDegree ≤ D) :
    ∀ p ∈ doubled s, p.totalDegree ≤ D := by
  intro p hp
  rcases Finset.mem_union.mp hp with hp | hp
  · exact h p hp
  · obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
    simpa only [totalDegree_neg] using h q hq

theorem doubled_decides (h : Invariant s Q) : Decides (doubled s) Q := by
  intro x y ha
  apply h x y
  intro p hp
  have hu := ha p (Finset.mem_union_left _ hp)
  have hv := ha (-p) (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p,hp,rfl⟩))
  simp only [eval_neg,neg_pos] at hv
  grind

/-- Elimination controls the list of distinct strict tests even
when the original formula has many occurrences or alternations. -/
theorem formula_decides (q : SignFormula n k) (hk : k ≤ n)
    (hq : SharpLN.Delineation.ListBound q.tests D) :
    ∃ s : Finset (RPoly k), Decides s q.realize ∧
      s.card ≤ 2*SharpLN.Delineation.price n D ∧
      ∀ p ∈ s, p.totalDegree ≤ SharpLN.Delineation.price n D := by
  obtain ⟨T,ht,hb⟩ := SignTower.build q.tests hq
  exact ⟨_,doubled_decides (T.invariant q ht),
    (doubled_card _).trans (Nat.mul_le_mul_left _ (hb k hk).card),doubled_degree (hb k hk).degree⟩

end SharpPeriods.Volumes
