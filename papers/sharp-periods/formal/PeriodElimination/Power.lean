module

public import PeriodElimination.Tests

@[expose] public section

/-!
# A fixed power bound for one elimination step
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Elimination

open scoped BigOperators

open SharpLN.Delineation SharpPeriods.Height Finset

def cap (u b k : ℕ) := u^(b^k)

variable {u b k x y : ℕ}

theorem cap_step (u b k : ℕ) : cap u b (k+1) = (cap u b k)^b := by
  rw [cap,pow_succ,pow_mul,cap]

theorem cap_add (u b k j : ℕ) : cap (cap u b k) b j = cap u b (k+j) := by
  simp only [cap,pow_add,pow_mul]

theorem cap_zero (u b : ℕ) : cap u b 0 = u := by simp [cap]

structure Valid (u b : ℕ) : Prop where
  two : 2 ≤ b
  le : b ≤ u

namespace Valid

variable (h : Valid u b)
include h

theorem mono {j : ℕ} (hk : k ≤ j) : cap u b k ≤ cap u b j :=
  Nat.pow_le_pow_right (by have := h.two; have := h.le; omega)
    (Nat.pow_le_pow_right (by have := h.two; omega) hk)

theorem lower (k : ℕ) : u ≤ cap u b k := by
  simpa only [cap_zero] using h.mono (Nat.zero_le k)

theorem grow (k : ℕ) : Valid (cap u b k) b := ⟨h.two,h.le.trans (h.lower k)⟩

theorem pow (hx : x ≤ cap u b k) (hy : y ≤ b) : x^y ≤ cap u b (k+1) := by
  rw [cap_step]
  exact (Nat.pow_le_pow_left hx _).trans
    (Nat.pow_le_pow_right (by have := h.grow k; have := this.le; have := h.two; omega) hy)

theorem mul (hx : x ≤ cap u b k) (hy : y ≤ cap u b k) : x*y ≤ cap u b (k+1) := by
  have ht : (cap u b k)^2 ≤ cap u b (k+1) := h.pow le_rfl h.two
  rw [pow_two] at ht
  exact (Nat.mul_le_mul hx hy).trans ht

theorem add (hx : x ≤ cap u b k) (hy : y ≤ cap u b k) : x+y ≤ cap u b (k+1) :=
  (Nat.add_le_add hx hy).trans ((two_mul _).symm.le.trans
    (h.mul (h.two.trans (h.grow k).le) le_rfl))

theorem factorial (hx : x ≤ b) : x.factorial ≤ cap u b (k+1) :=
  (Nat.factorial_le_pow _).trans (h.pow (hx.trans (h.grow k).le) hx)

end Valid

end SharpPeriods.Elimination
