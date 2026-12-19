module

public import SharpPfaffian.Pfaffian.Main

@[expose] public section

/-!
# Finite interval partitions on the line

This spells out ordinary o-minimality over any parameter set.
At a given pair the same exponent bounds the number of
components used to produce the partition.
-/

set_option autoImplicit false

noncomputable section

namespace SharpLN.Pfaffian

open SharpLN.Extension SharpLN.LN SharpLN.Filtration SharpLN.Presentation Set


def OMinimal (L : Assignment) : Prop :=
  ∀ A S : Set ℝ, A.Definable₁ (SharpPeriods.Language.language L) S →
    ∃ N, Unary.IntervalPartition S N

theorem Full.interval {L B : Assignment} {E U : ℕ → ℕ} (h : Full L B E U)
    {F D : ℕ} {S : Set (RealSpace 1)} (hs : B 1 S F D) :
    Unary.IntervalPartition (Unary.trace S) ((D+2)^E F) :=
  Unary.partition_of_components (h.components _ _ _ _ hs)

theorem General.o_minimal {L : Assignment} (hg : General L) : OMinimal L := by
  obtain ⟨B, E, U, h⟩ := hg
  intro A S hS
  have hd : A.Definable (SharpPeriods.Language.language L) {x : RealSpace 1 | x 0 ∈ S} := hS
  obtain ⟨F, D, hx⟩ := (h.exhaustive _ _).mpr (hd.mono (subset_univ _))
  exact ⟨_, h.interval hx⟩

def LineClaims := (∀ s, OMinimal (Chosen s)) ∧ OMinimal Pfaffian.Atoms

theorem o_minimal : LineClaims :=
  ⟨fun s => (unrestricted_pfaffian.1 s).2.2.1.o_minimal, unrestricted_pfaffian.2.2.1.o_minimal⟩


end SharpLN.Pfaffian
