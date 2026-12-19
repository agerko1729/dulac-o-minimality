module

public import Mathlib.Computability.Primrec.Basic

@[expose] public section

/-!
# A primitive-recursive bound for a uniform tower of extensions

Charge all scalar stages at the largest format queried anywhere
in the tower. Only the degree bound is iterated at that format.
This exhibits a single primitive-recursive function of stage and
input format.
-/

set_option autoImplicit false

noncomputable section

namespace SharpLN.Extension

namespace Tower

/-- Universal bounds independent of the input expansion. -/
structure StageRate where
  query : ℕ → ℕ
  exponent : ℕ → ℕ → ℕ
  query_pr : Primrec query
  exp_pr : Primrec₂ exponent
  query_mono : Monotone query
  exp_mono : ∀ {a b c d}, a ≤ b → c ≤ d → exponent a c ≤ exponent b d
  query_large : ∀ F, F ≤ query F
  exp_large : ∀ F b, b ≤ exponent F b

namespace StageRate

variable (C : StageRate) (E : ℕ → ℕ)

/-- Iterate only the universal format query. -/
def index (F i : ℕ) : ℕ := Nat.rec F (fun _ x => C.query x) i

def iterate (F i : ℕ) : ℕ := Nat.rec (E F) (fun _ b => C.exponent F b) i

/-- Stage and format are both arguments of the primitive-recursive function. -/
def bound (j F : ℕ) := C.iterate E (C.index F j) j

theorem primrec (h : Primrec E) : Primrec₂ (C.bound E) := by
  have hq : Primrec₂ C.index :=
    Primrec.nat_rec .id (C.query_pr.comp₂ (Primrec.snd.comp₂ .right))
  have he : Primrec₂ (C.iterate E) :=
    Primrec.nat_rec h (C.exp_pr.comp₂ .left (Primrec.snd.comp₂ .right))
  exact he.comp₂ (hq.comp₂ .right .left) .left

theorem index_shift (j F : ℕ) : C.index F (j+1) = C.index (C.query F) j := by
  induction j with
  | zero => rfl
  | succ j ih => exact congrArg C.query ih

theorem index_stage (F : ℕ) : Monotone (C.index F) :=
  monotone_nat_of_le_succ fun _ => C.query_large _

theorem index_format (j : ℕ) : Monotone (fun F => C.index F j) := by
  intro F G h
  induction j with
  | zero => exact h
  | succ j ih => exact C.query_mono ih

theorem iterate_stage (F : ℕ) : Monotone (C.iterate E F) :=
  monotone_nat_of_le_succ fun _ => C.exp_large _ _

theorem iterate_format (hm : Monotone E) (j : ℕ) :
    Monotone (fun F => C.iterate E F j) := by
  intro F G h
  induction j with
  | zero => exact hm h
  | succ j ih => exact C.exp_mono h ih

theorem mono (hm : Monotone E) {i j F G : ℕ} (hi : i ≤ j) (hf : F ≤ G) :
    C.bound E i F ≤ C.bound E j G :=
  (C.iterate_format E hm i ((C.index_stage F hi).trans (C.index_format j hf))).trans
    (C.iterate_stage E _ hi)

theorem step (j F : ℕ) :
    C.exponent F (C.bound E j (C.query F)) ≤ C.bound E (j+1) F := by
  unfold bound
  rw [← C.index_shift]
  exact C.exp_mono (C.index_stage F (Nat.zero_le (j+1))) le_rfl

end StageRate

end Tower

end SharpLN.Extension
