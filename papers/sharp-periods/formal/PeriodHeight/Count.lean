module

public import PeriodHeight.Volume
public import PeriodDomains.Majorant

@[expose] public section

/-!
# Integer comparison with the manuscript's hierarchy

Each addition, multiplication, power or factorial requires
at most one further iteration of the level-zero function.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Height

open scoped BigOperators

open SharpPeriods.Connection Finset Function Flat.Volume

def Within (s k x : ℕ) := x ≤ levelZero^[k] s

namespace Within

variable {s k j a b : ℕ}

theorem up (h : Within s k a) (he : k ≤ j) : Within s j a :=
  h.trans (levelZero_iterate s he)

theorem down (h : Within s k b) (he : a ≤ b) : Within s k a := he.trans h

private theorem lift {f : ℕ → ℕ → ℕ} (h : Within s k a) (g : Within s j b)
    (hf : ∀ t, a ≤ t → b ≤ t → f a b ≤ levelZero t) :
    Within s (max k j + 1) (f a b) := by
  rw [Within, Function.iterate_succ_apply']
  exact hf _ (h.up (le_max_left ..)) (g.up (le_max_right ..))

theorem add (h : Within s k a) (g : Within s j b) : Within s (max k j+1) (a+b) :=
  lift h g fun t ht hu =>
    (show a+b ≤ (t+1)^2 by nlinarith).trans ((Nat.pow_le_pow_right (by omega)
      (show 2 ≤ 4 by omega)).trans ((Nat.le_succ _).trans (levelZero_lower t)))

theorem mul (h : Within s k a) (g : Within s j b) : Within s (max k j+1) (a*b) :=
  lift h g fun t ht hu => (Nat.mul_le_mul ht hu).trans (le_trans (by nlinarith) (levelZero_lower t))

theorem pow (h : Within s k a) (g : Within s j b) : Within s (max k j+1) (a^b) :=
  lift h g fun _ ht hu => power_le_levelZero ht hu

theorem factorial (h : Within s k a) : Within s (k+1) a.factorial := by
  simpa only [max_self] using (h.pow h).down (Nat.factorial_le_pow a)

end Within

theorem columns_le (m d q : ℕ) : columnCount m d q ≤ (m+q) * count m d q := by
  unfold columnCount Column Axis
  rw [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
  apply Nat.mul_le_mul_left
  refine (powers_le ..).trans (Nat.pow_le_pow_left ?_ _)
  exact Nat.succ_le_succ (Nat.mul_le_mul_right _ (Nat.sub_le _ _))

theorem arity_le (m d l : ℕ) : Volumes.arity m d l ≤ (l+2)*(d+1)^m := by
  change Fintype.card (Slot m d (l+2)) ≤ _
  unfold Connection.Slot
  rw [Fintype.card_prod, Fintype.card_fin]
  exact Nat.mul_le_mul_left _ (powers_le ..)

end SharpPeriods.Height
