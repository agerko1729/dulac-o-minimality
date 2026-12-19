module

public import PeriodDomains.Syntax
public import PeriodDomains.ZeroCycles
public import SharpPeriods.Partition

@[expose] public section

/-!
# The explicit integer majorant for degree-zero periods

Four iterations of the elementary majorant suffice here. This
estimate concerns the construction for zero-cycles only.
-/

set_option autoImplicit false

open SharpLN.Presentation.Arity (index_le_power)

namespace SharpPeriods

/-- Format K(N) from Theorem 1.1. -/
def periodFormat (N : ℕ) := levelZero^[2^20+N] (2^20+N)

theorem levelZero_primrec : Primrec levelZero := by
  have hp : Primrec₂ (fun x y : ℕ => x ^ y) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  exact hp.comp (.const 2) (hp.comp .succ (.const 4))

theorem periodFormat_primrec : Primrec periodFormat := by
  have h : Primrec (fun N : ℕ => 2^20 + N) := Primrec.nat_add.comp (.const _) .id
  exact Primrec.nat_iterate h h (levelZero_primrec.comp₂ .right)

theorem levelZero_mono : Monotone levelZero := by
  intro t t' h
  unfold levelZero
  gcongr

theorem levelZero_lower (t : ℕ) : (t+1)^4 + 1 ≤ levelZero t :=
  index_le_power (by decide : 2 ≤ 2) _

theorem levelZero_large (t : ℕ) : t+2 ≤ levelZero t := by
  have h : t+1 ≤ (t+1)^4 := by
    simpa using Nat.pow_le_pow_right (by omega : 0 < t+1) (show 1 ≤ 4 by decide)
  exact (Nat.succ_le_succ h).trans (levelZero_lower t)

theorem levelZero_iterate (t : ℕ) : Monotone (fun k : ℕ => levelZero^[k] t) := by
  apply monotone_nat_of_le_succ
  intro i
  rw [Function.iterate_succ_apply']
  exact (Nat.le_add_right _ _).trans (levelZero_large _)

theorem periodFormat_large (N : ℕ) : N ≤ periodFormat N :=
  (Nat.le_add_left _ _).trans (levelZero_iterate _ (Nat.zero_le _))

theorem periodFormat_mono : Monotone periodFormat := by
  intro N M h
  unfold periodFormat
  have h' : 2^20 + N ≤ 2^20 + M := Nat.add_le_add_left h _
  exact ((levelZero_mono.iterate _) h').trans (levelZero_iterate _ h')

theorem power_le_levelZero {x y t : ℕ} (hx : x ≤ t) (hy : y ≤ t) : x^y ≤ levelZero t := by
  have h := index_le_power (by decide : 2 ≤ 2) t
  calc
    x^y ≤ (2^t)^y := Nat.pow_le_pow_left (by omega) _
    _ ≤ (2^t)^t := Nat.pow_le_pow_right (by positivity) hy
    _ = 2^(t*t) := (pow_mul ..).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by ring_nf; omega)

namespace Boxes

variable {a b m q h N : ℕ}

/-- The bound on the incidence tests follows from the template
syntax. Each of the dimensions may be bounded separately. -/
theorem zeroPrice_majorant (ha : a ≤ N) (hb : b ≤ N) (hm : m ≤ N) (hq : q ≤ N) (hh : h ≤ N) :
    zeroPrice b a m q (((N+2)^N + 2)^cadExponent (a+q+h)) ≤ levelZero^[4] (2^20+N) := by
  let t := 2^20+N
  let u := levelZero t
  let v := levelZero u
  let w := levelZero v
  let T := ((N+2)^N+2)^cadExponent (a+q+h)
  have ht : 1000+N ≤ t := by unfold t; omega
  have hu : t+2 ≤ u := levelZero_large t
  have hv : u+2 ≤ v := levelZero_large u
  have hw : v+2 ≤ w := levelZero_large v
  have hdim : a+q+h+2 ≤ u := by
    have hlow : (t+1)^4 + 1 ≤ u := levelZero_lower t
    ring_nf at hlow
    omega
  have hexp : cadExponent (a+q+h) ≤ v := power_le_levelZero (by omega) hdim
  have hd : (N+2)^N ≤ u := power_le_levelZero (by omega) (by omega)
  have hT : T ≤ w := power_le_levelZero (by omega) hexp
  change zeroPrice b a m q T ≤ levelZero w
  refine le_trans ?_ (levelZero_lower w)
  have h₁ := Nat.mul_le_mul hT (show q ≤ w by omega)
  have h₂ := Nat.mul_le_mul hT (show T+2 ≤ w+2 by omega)
  have h₃ : 10*w ≤ w^2 := by
    rw [pow_two]
    exact Nat.mul_le_mul_right _ (by omega)
  unfold zeroPrice
  ring_nf at h₁ h₂ h₃ ⊢
  omega

theorem zeroPrice_format (ha : a ≤ N) (hb : b ≤ N) (hm : m ≤ N) (hq : q ≤ N) (hh : h ≤ N) :
    zeroPrice b a m q (((N+2)^N + 2)^cadExponent (a+q+h)) ≤ periodFormat N :=
  (zeroPrice_majorant ha hb hm hq hh).trans (levelZero_iterate _ (by omega : 4 ≤ 2^20 + N))

end Boxes
end SharpPeriods
