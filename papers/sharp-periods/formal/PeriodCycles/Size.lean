module

public import PeriodCycles.Quantify
public import PeriodDomains.Majorant

@[expose] public section

/-!
# Elementary arithmetic in the period majorant

Each elementary operation costs at most one iteration.
The elimination of a whole quantifier block costs at
most three.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Cycles

open SharpLN.LN Set MeasureTheory Volumes Boxes

namespace Size

def height (t j : ℕ) := levelZero^[j] (2^20+t)

theorem primitive (j : ℕ) : Primrec (fun t => height t j) :=
  Primrec.nat_iterate (.const j) (Primrec.nat_add.comp (.const _) .id) (levelZero_primrec.comp₂ .right)

theorem monotone (j : ℕ) : Monotone (fun t => height t j) :=
  fun _ _ h => (levelZero_mono.iterate j) (Nat.add_le_add_left h _)

theorem step (t j : ℕ) : height t (j+1) = levelZero (height t j) :=
  Function.iterate_succ_apply' _ _ _

def Fits (t j x : ℕ) : Prop := x ≤ height t j

namespace Fits

variable {t p q x y : ℕ}

theorem start (h : x ≤ t) : Fits t 0 x := h.trans (Nat.le_add_left _ _)

theorem const (t : ℕ) (h : x ≤ 2^20) : Fits t 0 x := h.trans (Nat.le_add_right _ _)

theorem one (t : ℕ) : Fits t 0 1 := const t (by decide)

theorem two (t : ℕ) : Fits t 0 2 := const t (by decide)

theorem widen (hx : Fits t p x) (hp : p ≤ q) : Fits t q x :=
  hx.trans (levelZero_iterate _ hp)

theorem cap (hx : Fits t p x) (hp : p ≤ 2^20+t) : x ≤ periodFormat t := hx.widen hp

theorem merge (hx : Fits t p x) (hy : Fits t q y) : Fits t (max p q) (max x y) :=
  max_le (hx.widen (le_max_left _ _)) (hy.widen (le_max_right _ _))

theorem add (hx : Fits t p x) (hy : Fits t q y) : Fits t (max p q+1) (x+y) := by
  unfold Fits
  rw [step]
  let z := height t (max p q)
  have h : max x y ≤ z := hx.merge hy
  refine (show x+y ≤ z+z by omega).trans (le_trans ?_ (levelZero_lower z))
  ring_nf
  omega

theorem mul (hx : Fits t p x) (hy : Fits t q y) : Fits t (max p q+1) (x*y) := by
  unfold Fits
  rw [step]
  let z := height t (max p q)
  have h : max x y ≤ z := hx.merge hy
  refine (Nat.mul_le_mul (show x ≤ z by omega) (show y ≤ z by omega)).trans
    (le_trans ?_ (levelZero_lower z))
  ring_nf
  omega

theorem pow (hx : Fits t p x) (hy : Fits t q y) : Fits t (max p q+1) (x^y) := by
  unfold Fits
  rw [step]
  exact power_le_levelZero (hx.widen (le_max_left _ _)) (hy.widen (le_max_right _ _))

theorem project (hx : Fits t p x) (hy : Fits t q y) : Fits t (max p q+3) (Tests.projectCost x y) := by
  have he := (const t (x := 10) (by decide)).pow hx
  have h := (two t).mul ((hy.add (two t)).pow he)
  exact h.widen (by omega)

end Fits

end Size


end SharpPeriods.Cycles
