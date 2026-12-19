module

public import SharpPfaffian.Uniform.Criterion

@[expose] public section

/-!
# Uniformity of the sharp expansion criterion

One primitive recursive response works for every format function and
every monotone source rate. The query format can be chosen before
the source rate, the blocks and the generators are given.
-/

namespace SharpLN.Uniform

open LN Filtration Set Presentation Presentation.Arity
open Extension (Charges Seed Sharp CellEstimate)

set_option autoImplicit false

noncomputable section

def Claims : Prop :=
  ∃ P : ℕ → ℕ → ℕ, Primrec₂ P ∧
    (∀ f g h k, f ≤ g → h ≤ k → P f h ≤ P g k) ∧
    ∀ U : ℕ → ℕ, Primrec U → Monotone U →
    ∃ K : ℕ → ℕ, Primrec K ∧ Monotone K ∧ (∀ F, F ≤ K F) ∧
    ∀ H : ℕ → ℕ, Monotone H →
    ∀ R : Blocks, SourceEstimate R H → PrimitiveWalls R U H →
      let E := fun F => P (K F) (H (K F))
      CoverBounds (sources R) compress K E ∧
      ∀ L : Assignment, Charges L R U H →
        Sharp L (Seed L R) E ∧ CellEstimate (Cost (Seed L R)) E K ∧
        ∀ n X F D, Cost (Seed L R) n X F D →
          table compress (sources R) n X (K F) ((D+2)^E F)

theorem criterion_verified : Claims := by
  refine ⟨stageRate, stageRate_primrec, fun _ _ _ _ hf hh => stageRate_mono hf hh, ?_⟩
  intro U pu hu
  refine ⟨stageFormat U, stageFormat_primrec pu, stageFormat_mono hu, le_stageFormat U, ?_⟩
  intro H hh R src walls
  refine ⟨covers_of_walls src walls hu hh, ?_⟩
  intro L ch
  exact ⟨sharp_of_walls src walls ch hu hh, cells_of_walls src walls ch hu hh,
    fun _ _ _ _ hx => table_of_walls src walls ch hu hh hx⟩

end

end SharpLN.Uniform
