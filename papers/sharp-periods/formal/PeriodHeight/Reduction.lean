module

public import PeriodHeight.Iteration

@[expose] public section

/-!
# Integral flat reduction

Real solutions can be projected and recovered on a principal
open defined over the integers. No rational heights of the
solutions themselves are required.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Height

open scoped BigOperators

open SharpPeriods.Connection Finset MvPolynomial Flat Set

variable {n a b : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {D : Data n ι}

def heightCap (r a b : ℕ) := (16+r+a+b)^(7^r)

def Reduction : Prop :=
  ∀ (n : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] (D : Data n ι) (a b : ℕ),
    D.size a → Arithmetic D b →
      ∃ E : Stage D, E.final ∧ E.bounded (4^Fintype.card ι*a) ∧
        Scale E (heightCap (Fintype.card ι) a b) ∧ IsOpen E.system.regular ∧ Dense E.system.regular

theorem integer_reduction : Reduction := by
  intro n ι _ _ D a b ha hb
  let r := Fintype.card ι
  let t := 16+r+a+b
  have hg := Stage.start_bound D ha
  have hd := Stage.enlarge hg (show a ≤ t by unfold t; omega)
  have ht : Scale (Stage.start D) t :=
    Scale.start (by unfold t; omega) (by unfold t r; omega) hd.1 (hb.mono (by unfold t; omega))
  obtain ⟨E, he, hD, hE⟩ := ht.reduce r hg (Finset.card_le_univ _)
  exact ⟨E, he, hD, hE, E.system.open_regular, E.system.dense_regular⟩

theorem heightCap_mono {r s c d : ℕ} (hr : r ≤ s) (ha : a ≤ c) (hb : b ≤ d) :
    heightCap r a b ≤ heightCap s c d := by
  unfold heightCap
  gcongr
  omega

end SharpPeriods.Height
