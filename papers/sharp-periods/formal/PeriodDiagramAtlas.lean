module

public import PeriodDiagram
public import PeriodDiagramAtlas.Template
public import PeriodWitness.Theorem

@[expose] public section

/-!
# Periods of charted finite de Rham diagrams

The geometric format is bounded by 630 iterations
of the level-zero function. The original degree
of the coefficient relation and cuts is retained
in the common sharp filtration.
-/

noncomputable section

set_option autoImplicit false

open SharpLN.LN Set SharpPeriods.Boxes

namespace SharpPeriods.Diagram.Charted

variable {b a m N j r : ℕ} {Z : Branch b a m N r}

attribute [local irreducible] Counts.upper levelZero Cycles.Size.height

theorem Given.price (h : Given j Z) : Z.Price (Counts.upper (j+625) N) := by
  rw [show j+625 = j+373+252 by omega]
  exact h.cost Witness.integrals_verified

theorem Presented.price (h : Presented Z) : Z.Price (Counts.upper 630 N) :=
  h.given.price

theorem Presented.price_format (h : Presented Z) : Z.Price (periodFormat N) :=
  h.price.widen (Counts.budget (by omega : 630 ≤ 2^20+N))

theorem periods_small : Conclusion Presented (Counts.upper 630) :=
  periods_of Witness.integrals_verified (Counts.upper_pr _) (Counts.upper_mono _) (fun _ => le_rfl)

theorem periods : Conclusion Presented periodFormat :=
  periods_of Witness.integrals_verified periodFormat_primrec periodFormat_mono
    (fun n => Counts.budget (by omega : 630 ≤ 2^20+n))

def Claims : Prop :=
  Conclusion Presented periodFormat ∧ Conclusion Presented (Counts.upper 630) ∧
  (∀ L, Converse.Integrals L → Converse.Included (Periods Presented periodFormat) L) ∧
  (∀ a N (S : Sections a), S.Syntax N → a ≤ N → ∀ t ∈ S.used,
    ∃! v : (S.scheme.bundle.fiber t).H S.dimension → ℂ, S.forms.ambient.Evaluates t S.dimension v) ∧
  (∀ b a m N j r (Z : Branch b a m N r), Given j Z → Z.Price (Counts.upper (j+625) N))

theorem verified : Claims :=
  ⟨periods,periods_small,fun _ h => included h _,fun _ _ S h ha _ ht =>
    S.existence ⟨_,_,(h.bounded ha).scheme⟩ ht,fun _ _ _ _ _ _ _ h => h.price⟩

end SharpPeriods.Diagram.Charted