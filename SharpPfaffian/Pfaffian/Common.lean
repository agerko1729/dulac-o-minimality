module

public import SharpPfaffian.Pfaffian.Main
public import SharpPfaffian.Pfaffian.Counted

@[expose] public section

/-!
# The literal finite-data cost comparison

A common primitive-recursive bound on the counted partial data
gives a single filtration, at degree one for the selected graphs.
-/

set_option autoImplicit false

noncomputable section

namespace SharpLN.Pfaffian

open SharpLN.Extension SharpLN.LN SharpLN.Filtration SharpLN.Presentation Set


def DataComparison : Prop :=
  ∀ (s : Selection) (v : ℕ → ℕ), Primrec v →
    CommonCharge s LNGraphs v ∧
      ∀ A H, Primrec H → Sharp LNGraphs A H → CommonCharge s A v

theorem counted_pfaffian : DataComparison := by
  intro s v hv
  have hc := (unrestricted_pfaffian.1 s).2.2.2
  have hh : ∀ A H, Primrec H → Sharp LNGraphs A H → CommonCharge s A v := by
    intro A H hp hs
    obtain ⟨_, _, ht⟩ := relative_extension
    obtain ⟨T⟩ := (ht _ _ _ hs hp).1
    exact prescribed_of_data s hs T hc hv
  refine ⟨?_, hh⟩
  obtain ⟨A, H, hp, hs⟩ := ln_base
  obtain ⟨B, E, U, hf, he⟩ := hh A H hp hs
  exact ⟨B, E, U, hf, fun _ _ _ _ hg hb => he _ _ _ _ hg (hb.transfer hs)⟩


end SharpLN.Pfaffian
