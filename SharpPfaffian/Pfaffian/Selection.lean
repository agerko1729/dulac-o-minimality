module

public import SharpPfaffian.Pfaffian.Language

@[expose] public section

/-!
# Choosing the named analytic graphs

The original open cells have analytic, base-definable walls.
A selection can keep precisely those domains, admit arbitrary
open definable domains, or further restrict the witnesses.
No chain solutions are added as predicates by this choice.
-/

set_option autoImplicit false

noncomputable section

namespace SharpLN.Pfaffian

open SharpLN.Extension SharpLN.LN SharpLN.Filtration SharpLN.Presentation Set


/-- Recursively open cylindrical cell. Missing walls give unbounded fibers. -/
inductive AnalyticCell : {p : ℕ} → Set (RealSpace p) → Prop where
  | point : AnalyticCell (univ : Set (RealSpace 0))
  | between {p : ℕ} {B : Set (RealSpace p)} {lo hi : Wall p} :
      AnalyticCell B →
      (∀ f ∈ lo, LNDefinable (sectionGraph B f) ∧ ∀ x ∈ B, AnalyticAt ℝ f x) →
      (∀ f ∈ hi, LNDefinable (sectionGraph B f) ∧ ∀ x ∈ B, AnalyticAt ℝ f x) →
      (∀ f ∈ lo, ∀ g ∈ hi, ∀ x ∈ B, f x < g x) → AnalyticCell (band B lo hi)

abbrev Selection := ∀ p n : ℕ, Witness p n → Prop

def original : Selection := fun _ _ g => AnalyticCell g.G

inductive Named (s : Selection) : {n : ℕ} → Set (RealSpace n) → Prop where
  | ln {n F D : ℕ} {X : Set (RealSpace n)} : LNGraphs n X F D → Named s X
  | pf {p n : ℕ} (g : Witness p n) : s p n g → g.supported → Named s g.graph

inductive Chosen (s : Selection) : Assignment where
  | ln {n F D : ℕ} {X : Set (RealSpace n)} : LNGraphs n X F D → Chosen s n X F D
  | pf {p n F D : ℕ} (g : Witness p n) :
      s p n g → g.charged LNGraphs F D → Chosen s (p+1) g.graph F D

theorem named_iff (s : Selection) {n : ℕ} (X : Set (RealSpace n)) :
    (∃ F D, Chosen s n X F D) ↔ Named s X := by
  constructor
  · rintro ⟨F, D, h⟩
    cases h with
    | ln hx => exact .ln hx
    | pf g hs hg => exact .pf g hs (Witness.supported_iff.mpr ⟨_, _, hg⟩)
  · intro h
    cases h with
    | ln hx => exact ⟨_, _, .ln hx⟩
    | pf g hs hg =>
      obtain ⟨F, D, h⟩ := Witness.supported_iff.mp hg
      exact ⟨F, D, .pf g hs h⟩

theorem chosen_sub (s : Selection) {n F D : ℕ} {X : Set (RealSpace n)}
    (h : Chosen s n X F D) : Pfaffian.Atoms n X F D := by
  cases h with
  | ln hx => exact .ln hx
  | pf g _ hg => exact .pf g hg

/-- First-order definability with real parameters. -/
def DefinableIn (L : Assignment) {n : ℕ} (X : Set (RealSpace n)) : Prop :=
  (univ : Set ℝ).Definable (SharpPeriods.Language.language L) X


end SharpLN.Pfaffian
