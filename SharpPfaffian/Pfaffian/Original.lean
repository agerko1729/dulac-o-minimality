module

public import SharpPfaffian.Pfaffian.OriginalCharges
public import SharpPfaffian.Pfaffian.Common

@[expose] public section

/-!
# Theorem 1.1 with the original charges

LN presentation minima and the degree-one charges for a fixed
family of Pfaffian graphs hold in the same sharp filtration.
-/

set_option autoImplicit false

noncomputable section

namespace SharpLN.Pfaffian

open SharpLN.Extension SharpLN.LN SharpLN.Filtration SharpLN.Presentation Set Tower


/-- Charge all original LN graphs even when the presentation
infimum is unattained. Each convention for the recursive
integer minima is covered by the same filtration. -/
structure WithOriginal (L B : Assignment) (E U : ℕ → ℕ) : Prop extends Full L B E U where
  originalGraphs : Filtration.OriginalGraphs B
  minimum : ∀ n (C : LN.Cell n) δ f, LN.LegalGraph C δ f →
    ∀ s : LN.RecursiveFormat.Convention,
      B (n+1) (LN.graph C f) (max 2 (max (LN.RecursiveFormat.charge s C δ f) (n+1))) 1

def Simultaneous (L : Assignment) : Prop :=
  (∃ B E U, WithOriginal L B E U) ∧
  ∀ A H, Sharp LNGraphs A H → ∀ (T : System A) (C : Tower.Family),
    (∀ n X k, C n X k → DefinableIn L X) → Bounded T C →
      ∃ B E U, WithOriginal L B E U ∧ ∀ n X k, C n X k → B n X (max 2 (max k n)) 1

variable {L : Assignment}

private theorem upgraded (hl : ∀ n X F D, LNGraphs n X F D → L n X F D)
    (hp : Prescribed L) : Simultaneous L := by
  have joint : ∀ A H, Sharp LNGraphs A H → ∀ (T : System A) (C : Tower.Family),
      (∀ n X k, C n X k → DefinableIn L X) → Bounded T C →
        ∃ B E U, WithOriginal L B E U ∧ ∀ n X k, C n X k → B n X (max 2 (max k n)) 1 := by
    intro A H hs T C hd hb
    obtain ⟨B, E, U, hf, hg⟩ := hp A H hs T (together C OriginalFamily)
      (fun n X k h => h.elim (hd n X k) (original_definable hl))
      (together_bounded hb (original_bounded hs T))
    have ho : Filtration.OriginalGraphs B := by
      intro n k c δ f ha
      simpa only [max_assoc, max_self] using hg _ _ _ (.inr (OriginalFamily.ln ha))
    exact ⟨B, E, U, ⟨hf, ho, fun _ _ _ _ h s => ho _ _ _ _ _ (minimum_atMost h s)⟩,
      fun n X k h => hg n X k (.inl h)⟩
  obtain ⟨A, H, _, hs, ⟨T⟩⟩ := ln_tower
  obtain ⟨B, E, U, hb, _⟩ := joint _ _ hs T OriginalFamily
    (fun _ _ _ h => original_definable hl h) (original_bounded hs T)
  exact ⟨⟨B, E, U, hb⟩, joint⟩

def OriginalClaims := Claims ∧ Simultaneous (Chosen original)

def AllChoices := Unrestricted ∧ (∀ s, Simultaneous (Chosen s)) ∧ Simultaneous Pfaffian.Atoms

theorem all_choices : AllChoices :=
  ⟨unrestricted_pfaffian,
    fun s => upgraded (fun _ _ _ _ h => Chosen.ln h) (unrestricted_pfaffian.1 s).2.2.2,
    upgraded (fun _ _ _ _ h => Pfaffian.Atoms.ln h) unrestricted_pfaffian.2.2.2⟩

/-- Theorem 1.1 with original LN costs and the family clause. -/
theorem sharp_ln_pfaffian_original : OriginalClaims :=
  ⟨effective_ln_pfaffian, all_choices.2.1 original⟩

def InputComparison : Prop :=
  ∀ (s : Selection) (v : ℕ → ℕ), Primrec v → ∀ A H, Primrec H → Sharp LNGraphs A H →
    ∃ B E U, WithOriginal (Chosen s) B E U ∧ ∀ p n k (g : Witness p n), s p n g →
      (DataCosts g LNGraphs (v k) ∨ DataCosts g A (v k)) → B (p+1) g.graph (max 2 (max k (p+1))) 1

theorem input_comparison : InputComparison := by
  intro s v hv A H hp hs
  obtain ⟨_, _, ht⟩ := relative_extension
  obtain ⟨T⟩ := (ht _ _ _ hs hp).1
  have hd : ∀ n X k, Counted s A v n X k → DefinableIn (Chosen s) X := by
    intro n X k hx
    cases hx with
    | pf g hg hb =>
      obtain ⟨F, D, ha⟩ := (named_iff s _).mpr (.pf g hg (hb.supported hs))
      exact (SharpPeriods.Language.definable_iff _).mpr ⟨F, D, Cost.atom ha⟩
  obtain ⟨B, E, U, hf, he⟩ := (all_choices.2.1 s).2 _ _ hs T _ hd (bounded_of_data s hs T hv)
  refine ⟨B, E, U, hf, fun _ _ _ g hg hh => he _ _ _ (.pf g hg ?_)⟩
  exact hh.elim (fun h => h.transfer hs) id


end SharpLN.Pfaffian
