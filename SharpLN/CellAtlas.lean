module

public import SharpLN.ChartStart
public import SharpLN.ChartStep
import Mathlib.Tactic.Linarith

/-!
# Normalization of extended LN cells

All intrinsic charts have the same primitive-recursive
budget. The only zero bound used here is in dimension one
with no Euler variable. The induction permits variable
radii, punctures, and intervening point coordinates.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN.LN.Charts

noncomputable section

open Annular

variable {n f t : ℕ} {δ : ℝ} {C : Cell n} {V E : ℕ → ℕ}

theorem normalize (hv : Counts V) (hp : 0 < δ) (hl : δ < 1) (hg : 1 / (1 - δ) ≤ (f : ℝ))
    (ho : C.orderedOnExtension δ) (ht : (C.extend δ).budget t) (ht' : t ≤ f) (r : Bool) :
    Atlas C δ (budget V f) r := by
  have hn := length_lt_cell_budget ht
  have ha : Atlas C δ ((growth V)^[n] (4 + f)) r := by
    clear hn
    induction C generalizing t with
    | nil => exact atlas_nil δ r (show 2 ≤ 4 + f by omega)
    | @snoc m C F ih =>
      let k := (growth V)^[m] (4 + f)
      have hk : f ≤ k := (Nat.le_add_left _ _).trans (iterate_mono V f (Nat.zero_le m))
      obtain ⟨c, u, hc, _, hcost⟩ := ht.2
      have hA := ih ho.1 hc (show c ≤ f by omega)
      rw [Function.iterate_succ_apply']
      exact hA.step fun U => next U hp hl (hg.trans (Nat.cast_le.mpr hk)) hv F ho ht (ht'.trans hk)
  exact ha.mono (iterate_mono V f (hn.le.trans ht'))

theorem of_graph (hv : Counts V) {g : Space n → ℂ} (H : GraphBudget C δ g f) (r : Bool) :
    Atlas C δ (budget V f) r := by
  obtain ⟨t, ht, hb⟩ := H.cell_budget
  obtain ⟨hp, hl, ho, _, _, c, k, _, _, hcost⟩ := H
  exact normalize hv hp hl (by linarith [Nat.cast_nonneg (α := ℝ) k]) ho hb ht r

def countBound (E : ℕ → ℕ) (k : ℕ) := (pullSize k + 2)^E (pullSize (pullSize k))

theorem countBound_primrec (hp : Primrec E) : Primrec (countBound E) :=
  (Primrec₂.unpaired'.1 Nat.Primrec.pow).comp
    (Primrec.nat_add.comp pullSize_primrec (.const _)) (hp.comp (pullSize_primrec.comp pullSize_primrec))

theorem counts_of_ordinary
    (h : ∀ B d N, RegularCounts 1 0 B d N → N ≤ ((d : ℝ) + 2)^E B) : Counts (countBound E) := by
  intro k t ht
  unfold countBound
  exact_mod_cast h _ _ _ ht

end

end SharpLN.LN.Charts
