module

public import SharpPfaffian.Pfaffian.Transfer
public import SharpPfaffian.Geometry.Step

@[expose] public section

/-!
# Theorem 1.1 and the relative extension

The scalar theorem produces a tower over each effectively sharp
base. The simultaneous conversion includes chains of every finite
length. For the LN base take the reduct to the declared outputs.
-/

set_option autoImplicit false

noncomputable section

namespace SharpLN.Pfaffian

open SharpLN.Extension SharpLN.LN SharpLN.Filtration SharpLN.Presentation Set


/-- The relative result also charges full joint graphs and tests
with free variables. -/
def Relative : Prop :=
  ∃ C : Tower.StageRate, Tower.Universal C ∧
    ∀ L A H, Sharp L A H → Primrec H → Nonempty (Tower.System A) ∧
      General (Triangular.adjoin A (Extension.Chain.Graphs A))

theorem relative_extension : Relative := by
  obtain ⟨C, hc⟩ := Triangular.scalar_step
  refine ⟨C, hc, fun _ _ _ hs hp => ?_⟩
  obtain ⟨T⟩ := Tower.exists_system hc hs hp
  obtain ⟨B, H, hr, hb⟩ := Extension.Chain.sharp_relative T
  exact ⟨⟨T⟩, _, _, _, complete_filtration hr hb⟩

theorem ln_tower : HasTower := by
  obtain ⟨A, H, hp, hs⟩ := ln_base
  obtain ⟨_, _, hr⟩ := relative_extension
  exact ⟨A, H, hp, hs, (hr _ _ _ hs hp).1⟩

theorem unrestricted_pfaffian : Unrestricted :=
  unrestricted_of_tower ln_tower

/-- The main theorem, including its simultaneous cost comparison
for the chosen family over one common tower. -/
theorem effective_ln_pfaffian : Claims :=
  unrestricted_pfaffian.1 original


end SharpLN.Pfaffian
