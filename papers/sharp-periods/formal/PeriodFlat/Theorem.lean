module

public import PeriodFlat.Step
public import PeriodConnection.Open

@[expose] public section

/-!
# Flat reduction of a rational system

There is at most one elimination for each state. The
result has zero polynomial curvature, an exact rational
map to the original system and constant coordinate
projection in the other direction on solutions.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Flat

open scoped BigOperators

open SharpPeriods.Connection Finset MvPolynomial Set

variable {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]


omit [Fintype ι] [DecidableEq ι] in
theorem Data.open_regular (D : Data n ι) : IsOpen D.regular :=
  isOpen_ne_fun D.den.continuous_eval continuous_const

omit [Fintype ι] [DecidableEq ι] in
theorem Data.dense_regular (D : Data n ι) : Dense D.regular := by
  have he : ∃ x : Point n, eval x D.den ≠ 0 := by
    by_contra! h
    exact D.nonzero (MvPolynomial.funext fun x => by simpa using h x)
  obtain ⟨x, hx⟩ := he
  have hh : Param (fun z => eval z D.den) D.den.totalDegree := ⟨_, le_rfl, fun _ => rfl⟩
  exact hh.dense x hx

namespace Stage

variable {D₀ : Data n ι} {a b : ℕ}

theorem enlarge {E : Stage D₀} (h : E.bounded a) (he : a ≤ b) : E.bounded b :=
  ⟨⟨h.1.1.trans he, fun i => (h.1.2 i).mono he⟩,
    ⟨h.2.1.1.trans he, fun i => (h.2.1.2 i).mono he⟩, h.2.2.mono he⟩

theorem reduce (k : ℕ) (E : Stage D₀) (h : E.bounded a) (hk : E.active.card ≤ k) :
    ∃ T : Stage D₀, T.final ∧ T.bounded (4^k*a) := by
  induction k generalizing E a with
  | zero =>
    have he : E.final := by
      by_contra h'
      obtain ⟨C, hc, i, j, hn⟩ := E.next h'
      have := E.step_card hc hn
      omega
    exact ⟨E, he, by simpa using h⟩
  | succ k ih =>
    by_cases he : E.final
    · exact ⟨E, he, enlarge h (Nat.le_mul_of_pos_left _ (by positivity))⟩
    obtain ⟨C, hc, i, j, hn⟩ := E.next he
    have hh := E.step_card hc hn
    simpa only [pow_succ, mul_assoc] using ih (E.step hc hn) (E.step_bound hc hn h) (by omega)

end Stage

def Reduction : Prop :=
  ∀ (n : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] (D : Data n ι) (k : ℕ), D.size k →
    ∃ E : Stage D, E.final ∧ E.bounded (4^Fintype.card ι*k) ∧
      IsOpen E.system.regular ∧ Dense E.system.regular

theorem rational_reduction : Reduction := by
  intro n ι _ _ D k h
  obtain ⟨E, he, hb⟩ := Stage.reduce (Fintype.card ι) (Stage.start D) (Stage.start_bound D h)
    (Finset.card_le_univ _)
  exact ⟨E, he, hb, E.system.open_regular, E.system.dense_regular⟩

end SharpPeriods.Flat
