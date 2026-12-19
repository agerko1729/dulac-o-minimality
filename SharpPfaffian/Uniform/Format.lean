module

public import SharpPfaffian.Uniform.Scale
public import SharpPfaffian.Extension.Criterion

@[expose] public section

/-!
# Where a stage reads the previous exponent

Compact covers and input tables first receive a common format.
The Boolean and quantifier budget and the back-projection used
for component selection determine the largest query needed at
each step of the cell induction.
-/

namespace SharpLN.Uniform

open LN Filtration Set Presentation Presentation.Arity
open Presentation.CompactInduction (coverTotal coverTotal_mono coverTotal_primrec)

set_option autoImplicit false

noncomputable section

variable {U H : ℕ → ℕ} {f g h k : ℕ}

/-- A common bound for the format of charged inputs and compact covers. -/
def common (U : ℕ → ℕ) (f : ℕ) := f + U f + coverTotal U f

def commonRate (U H : ℕ → ℕ) (f : ℕ) := H (common U f) + rate (common U f) (H (common U f))

theorem common_mono (hu : Monotone U) : Monotone (common U) :=
  fun _ _ he => Nat.add_le_add (Nat.add_le_add he (hu he)) (coverTotal_mono hu he)

theorem common_primrec (pu : Primrec U) : Primrec (common U) :=
  Primrec.nat_add.comp (Primrec.nat_add.comp .id pu) (coverTotal_primrec pu)

theorem le_common (U : ℕ → ℕ) (f : ℕ) : f ≤ common U f := by unfold common; omega

theorem commonRate_mono (hu : Monotone U) (hh : Monotone H) : Monotone (commonRate U H) := by
  intro f g he
  have hc := common_mono hu he
  exact Nat.add_le_add (hh hc) (rate_mono hc (hh hc))

abbrev localFormat (U : ℕ → ℕ) := coverFormat (common U)

abbrev localRate (U H : ℕ → ℕ) := coverExponent H (commonRate U H)

/-- Only the first coordinate of the syntactic budget is used here.
It is independent of the rate used in the second coordinate. -/
def tableFormat (U : ℕ → ℕ) (f : ℕ) := (finalBudget (localFormat U) (fun _ => 0) f).1

def selectFormat (U : ℕ → ℕ) (f : ℕ) := selectionFormat (common U) (tableFormat U f)

theorem tableFormat_eq (U H : ℕ → ℕ) (f : ℕ) :
    (finalBudget (localFormat U) (localRate U H) f).1 = tableFormat U f :=
  budget_format_independent _ _ _ _ _

theorem tableFormat_mono (hu : Monotone U) : Monotone (tableFormat U) :=
  fun _ _ h => (finalBudget_mono (coverFormat_mono (common_mono hu)) monotone_const h).1

theorem le_tableFormat (U : ℕ → ℕ) (f : ℕ) : f ≤ tableFormat U f :=
  budget_format_le _ _ _ _

theorem tableFormat_primrec (pu : Primrec U) : Primrec (tableFormat U) :=
  Primrec.fst.comp (finalBudget_primrec (coverFormat_primrec (common_primrec pu)) (.const 0))

theorem selectFormat_mono (hu : Monotone U) : Monotone (selectFormat U) := by
  intro a b hab
  have h := tableFormat_mono hu hab
  exact common_mono hu (Nat.add_le_add (Nat.succ_le_succ h) (Nat.succ_le_succ h))

theorem selectFormat_primrec (pu : Primrec U) : Primrec (selectFormat U) :=
  (common_primrec pu).comp ((Primrec.nat_add.comp Primrec.succ Primrec.succ).comp
    (tableFormat_primrec pu))

theorem table_le_select (U : ℕ → ℕ) (f : ℕ) : tableFormat U f ≤ selectFormat U f :=
  le_trans (by omega) (le_common U (tableFormat U f+1+(tableFormat U f+1)))

theorem le_selectFormat (U : ℕ → ℕ) (f : ℕ) : f ≤ selectFormat U f :=
  (le_tableFormat U f).trans (table_le_select U f)

theorem common_le_select (hu : Monotone U) (f : ℕ) : common U f ≤ selectFormat U f := by
  have := le_tableFormat U f
  exact common_mono hu (show f ≤ tableFormat U f+1+(tableFormat U f+1) by omega)

/-- Bounds for one layer and for the back-projection of a selection. -/
def cap (f h : ℕ) := 57 + (11*f+13)*(h+2) + 122*(h+rate f h)

theorem cap_mono (hf : f ≤ g) (hh : h ≤ k) : cap f h ≤ cap g k := by
  have ha : (11*f+13)*(h+2) ≤ (11*g+13)*(k+2) := Nat.mul_le_mul (by omega) (by omega)
  have he := rate_mono hf hh
  unfold cap
  omega

theorem cap_primrec : Primrec₂ cap := by
  have hf : Primrec (fun p : ℕ × ℕ => 11*p.1+13) :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp (.const _) .fst) (.const _)
  have ha := Primrec.nat_mul.comp hf (Primrec.nat_add.comp .snd (.const 2))
  have hb : Primrec (fun p : ℕ × ℕ => p.2 + rate p.1 p.2) :=
    Primrec.nat_add.comp .snd (rate_primrec.comp .fst .snd)
  exact (Primrec.nat_add.comp (Primrec.nat_add.comp (.const _) ha)
    (Primrec.nat_mul.comp (.const _) hb)).to₂

def selectRate (f h : ℕ) := (cap f h + 3) ^ (4*f+3)

theorem selectRate_mono (hf : f ≤ g) (hh : h ≤ k) : selectRate f h ≤ selectRate g k :=
  (Nat.pow_le_pow_left (Nat.add_le_add_right (cap_mono hf hh) 3) _).trans
    (Nat.pow_le_pow_right (by omega) (by omega))

theorem selectRate_primrec : Primrec₂ selectRate :=
  ((Primrec₂.unpaired'.1 Nat.Primrec.pow).comp
    (Primrec.nat_add.comp (cap_primrec.comp .fst .snd) (.const _))
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (.const _) .fst) (.const _))).to₂

/-- The largest query after the last arity step. -/
def stageFormat (U : ℕ → ℕ) (f : ℕ) := selectFormat U (total (selectFormat U) f)

theorem stageFormat_mono (hu : Monotone U) : Monotone (stageFormat U) :=
  (selectFormat_mono hu).comp (total_mono (selectFormat_mono hu))

theorem stageFormat_primrec (pu : Primrec U) : Primrec (stageFormat U) :=
  (selectFormat_primrec pu).comp (total_primrec (selectFormat_primrec pu))

theorem select_le_stage (hu : Monotone U) (f : ℕ) :
    selectFormat U f ≤ stageFormat U f :=
  selectFormat_mono hu ((Nat.le_succ f).trans (iter_le _ _ _))

theorem le_stageFormat (U : ℕ → ℕ) (f : ℕ) : f ≤ stageFormat U f :=
  (Nat.le_succ f).trans ((iter_le _ _ _).trans (le_selectFormat U _))

/-- A common exponent for charged inputs, covers, tables, component
selection, and cells. It also dominates the independent format. -/
def stageRate (f h : ℕ) := f + h + rate f h + selectRate f h + rate f (selectRate f h)

theorem stageRate_mono (hf : f ≤ g) (hh : h ≤ k) : stageRate f h ≤ stageRate g k :=
  Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hf hh) (rate_mono hf hh))
    (selectRate_mono hf hh)) (rate_mono hf (selectRate_mono hf hh))

theorem stageRate_primrec : Primrec₂ stageRate := by
  have h : Primrec (fun p : ℕ × ℕ => selectRate p.1 p.2) := selectRate_primrec.comp .fst .snd
  exact (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_add.comp
    (Primrec.nat_add.comp .fst .snd) (rate_primrec.comp .fst .snd)) h)
    (rate_primrec.comp .fst h)).to₂

theorem le_stageRate (f h : ℕ) : f ≤ stageRate f h := by unfold stageRate; omega

abbrev stageExponent (U H : ℕ → ℕ) (f : ℕ) := stageRate (stageFormat U f) (H (stageFormat U f))

theorem stageExponent_mono (hu : Monotone U) (hh : Monotone H) : Monotone (stageExponent U H) :=
  fun _ _ h => stageRate_mono (stageFormat_mono hu h) (hh (stageFormat_mono hu h))

theorem stageExponent_primrec (pu : Primrec U) (ph : Primrec H) : Primrec (stageExponent U H) :=
  stageRate_primrec.comp (stageFormat_primrec pu) (ph.comp (stageFormat_primrec pu))

end

end SharpLN.Uniform
