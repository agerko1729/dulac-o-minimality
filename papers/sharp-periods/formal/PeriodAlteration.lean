module

public import PeriodAlteration.Atlas
public import PeriodAlteration.OrderBound
public import PeriodAlteration.Cost

@[expose] public section

/-!
# Quantitative alteration of any complex polynomial divisor
-/

namespace SharpPeriods.Alteration

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-- Two compactness assertions. The polynomial list covers every compact set
by compact pieces. The rational list covers the full principal open by the
good loci of compact pieces and keeps the hyperplane at infinity. -/
structure Claims : Prop where
  polynomial : ∀ (n : ℕ) (P : Boxes.CPoly n), P ≠ 0 →
    ∃ (s : Finset (Chart (pol P))) (M : ℕ), CompactLifting s ∧
      ∀ A ∈ s, ∀ p ∈ A.V.part, A.order p ≤ M
  projective : ∀ (n : ℕ) (P : Boxes.CPoly n), P ≠ 0 → Nonempty (Projective.Atlas P)

theorem verified : Claims :=
  ⟨fun _ _ h => bounded_alteration h,fun _ _ h => Projective.atlas h⟩

end
end SharpPeriods.Alteration
