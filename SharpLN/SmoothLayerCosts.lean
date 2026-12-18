module

public import SharpLN.SmoothColorCosts

@[expose] public section

/-!
# Cost of iterating an age of cuts

Each layer keeps all old cuts and adds a polynomial
number of new ones. Only the target dimension many
layers are required.
-/

namespace SharpLN.SmoothSA.Flags

set_option autoImplicit false

def layerCost (a n : ℕ) := (3*a+3)^n

def buildCost (a : ℕ → ℕ → ℕ) (m q : ℕ) := layerCost (a m q) q

theorem buildCost_primrec {a : ℕ → ℕ → ℕ} (ha : Primrec₂ a) : Primrec₂ (buildCost a) := by
  have hp : Primrec₂ (fun i j : ℕ => i^j) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  exact hp.comp₂ (Primrec.nat_add.comp₂ (Primrec.nat_mul.comp₂ (.const _) ha) (.const _)) .right

theorem layerCost_le {n k : ℕ} (a : ℕ) (hn : n ≤ k) : layerCost a n ≤ layerCost a k :=
  Nat.pow_le_pow_right (by omega) hn

theorem layerCost_pos (n a : ℕ) : 1 ≤ layerCost a n := Nat.one_le_pow _ _ (by omega)

theorem layerCost_step (D n a : ℕ) :
    (D+2)^layerCost a n + ((D+2)^layerCost a n+2)^a ≤ (D+2)^layerCost a (n+1) := by
  let u := layerCost a n
  have hu : 1 ≤ u := layerCost_pos _ _
  refine (Nat.add_le_add_left (price_comp D u a) _).trans ((price_sum D u ((u+2)*a)).trans ?_)
  apply Nat.pow_le_pow_right (by omega)
  rw [layerCost,pow_succ]
  change _ ≤ u*(3*a+3)
  calc
    _ ≤ u+(3*u)*a+u := Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _) hu
    _ ≤ (u+(3*u)*a+u)+u := Nat.le_add_right _ _
    _ = _ := by ring

end SharpLN.SmoothSA.Flags
