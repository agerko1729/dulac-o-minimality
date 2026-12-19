module

public import PeriodLogic.Finite
public import PeriodLogic.Quantify

@[expose] public section

/-!
# A common width for coefficient arrays, minors and chart parameters
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Logic

open scoped BigOperators

open SharpLN.LN SharpPeriods.Height SharpPeriods.Boxes Finset SharpPeriods.Connection

variable {b s n : ℕ}

def width (s : ℕ) := 8*(s+1)^4*(s+1)^s

def budget (s : ℕ) := 64+s+s.factorial+width s

structure Room (b s : ℕ) : Prop where
  base : 64 ≤ b
  size : s+2 ≤ b
  perm : s.factorial+1 ≤ b
  slots : width s+1 ≤ b

theorem budget_room (s : ℕ) : Room (budget s) s := by
  unfold budget
  constructor <;> omega

namespace Room

variable (h : Room b s)
include h

theorem two : 2 ≤ b := le_trans (by decide) h.base

theorem eight : 8 ≤ b := le_trans (by decide) h.base

theorem index (hn : n ≤ s) : n+1 ≤ b := (Nat.succ_le_succ hn).trans (le_trans (by omega) h.size)

theorem fin (hn : n ≤ s) : Fintype.card (Fin n) ≤ b := by
  simpa using (Nat.le_succ n).trans (h.index hn)

theorem fin' (hn : n ≤ s) : Fintype.card (Fin n)+1 ≤ b := by simpa using h.index hn

theorem perms (hn : n ≤ s) : Fintype.card (Equiv.Perm (Fin n))+1 ≤ b := by
  rw [Fintype.card_perm,Fintype.card_fin]
  exact (Nat.succ_le_succ (Nat.factorial_le hn)).trans h.perm

theorem powers (hn : n ≤ s) : Fintype.card (Power n s)+1 ≤ b := by
  apply le_trans _ h.slots
  apply Nat.succ_le_succ
  refine ((powers_le n s).trans (Nat.pow_le_pow_right (by omega) hn)).trans ?_
  exact Nat.le_mul_of_pos_left _ (by positivity)

end Room

private theorem first {x y : ℕ} (h : x ≤ y) : Within y 0 x := h

section
attribute [local irreducible] Within

theorem budget_le {t : ℕ} (h : 64 ≤ t) (hs : s ≤ t) : Within t 5 (budget s) := by
  have H : Within t 0 64 := first h
  have S : Within t 0 s := first hs
  have A : Within t 0 8 := H.down (by omega)
  have F : Within t 0 4 := H.down (by omega)
  have O : Within t 0 1 := H.down (by omega)
  have G := S.add O
  have W : Within t 4 (width s) := (A.mul (G.pow F)).mul (G.pow S)
  exact ((H.add S).add S.factorial).add W

end

end SharpPeriods.Logic
