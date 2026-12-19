module

public import SharpLN.SmoothSharpClosure

@[expose] public section

/-!
# Polynomial costs under simultaneous refinement

The depth of the refinement is bounded by the ambient
dimension. Growth at each step is polynomial in the
test budget and independent of the coefficients.
-/

namespace SharpLN.SmoothSA

open AnnularRecursion

set_option autoImplicit false

def growth (a t : ℕ) := (t+2)*(a+1)

def score (a t k : ℕ) := (2*growth a t + 2)^k

def colorCost (a : ℕ → ℕ) (m t : ℕ) := score (a m) t (m+2)

theorem colorCost_primrec {a : ℕ → ℕ} (ha : Primrec a) : Primrec₂ (colorCost a) := by
  have hp : Primrec₂ (fun i j : ℕ => i^j) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  have hg : Primrec₂ (fun m t => growth (a m) t) :=
    Primrec.nat_mul.comp₂ (Primrec.nat_add.comp₂ .right (.const _))
      (Primrec.succ.comp₂ (ha.comp₂ .left))
  exact hp.comp₂ (Primrec.nat_add.comp₂ (Primrec.nat_mul.comp₂ (.const _) hg) (.const _))
    (Primrec.nat_add.comp₂ .left (.const _))

theorem price_up (d : ℕ) {u : ℕ} (h : 1 ≤ u) : d ≤ (d+2)^u :=
  (show d ≤ (d+2)^1 by simp).trans (Nat.pow_le_pow_right (by omega) h)

theorem price_comp (d u v : ℕ) : ((d+2)^u+2)^v ≤ (d+2)^((u+2)*v) := by
  rw [pow_mul]
  exact Nat.pow_le_pow_left (by
    rw [pow_add]
    have h : 1 ≤ (d+2)^u := Nat.one_le_pow _ _ (by omega)
    have h' : 3 ≤ (d+2)^2 := (by decide : 3 ≤ 2^2).trans (Nat.pow_le_pow_left (by omega) _)
    exact (show (d+2)^u+2 ≤ (d+2)^u*3 by omega).trans (Nat.mul_le_mul_left _ h')) v

theorem price_sum (d u v : ℕ) : (d+2)^u+(d+2)^v ≤ (d+2)^(u+v+1) := by
  have hu := Nat.pow_le_pow_right (show 0 < d+2 by omega) (Nat.le_add_right u v)
  have hv := Nat.pow_le_pow_right (show 0 < d+2 by omega) (Nat.le_add_left v u)
  rw [pow_succ]
  calc
    _ ≤ (d+2)^(u+v)*2 := by omega
    _ ≤ _ := Nat.mul_le_mul_left _ (by omega)

theorem growth_bound (a t : ℕ) : 1 ≤ growth a t := Nat.mul_pos (by omega) (by omega)

theorem growth_cost (a t d : ℕ) : (d + (d+2)^t+2)^a ≤ (d+2)^growth a t := by
  have h : d+(d+2)^t+2 ≤ (d+2)^(t+2) := by
    simpa only [pow_one,show t+1+1=t+2 by omega,add_comm,add_left_comm,add_assoc] using price_sum d t 1
  rw [growth,pow_mul]
  exact (Nat.pow_le_pow_left h a).trans (Nat.pow_le_pow_right (by positivity) (by omega))

theorem score_pos (a t k : ℕ) : 1 ≤ score a t k := Nat.one_le_pow _ _ (by omega)

theorem score_next (a t k d : ℕ) :
    (d+2)^growth a t * ((d+2)^growth a t+2)^score a t k ≤ (d+2)^score a t (k+1) := by
  refine (Nat.mul_le_mul_left _ (price_comp _ _ _)).trans ?_
  rw [← pow_add]
  apply Nat.pow_le_pow_right (by omega)
  have h := Nat.le_mul_of_pos_right (growth a t) (score_pos a t k)
  change _ ≤ (2*growth a t+2)^(k+1)
  rw [pow_succ]
  change _ ≤ score a t k * (2*growth a t+2)
  calc
    _ ≤ growth a t * score a t k + (growth a t+2)*score a t k := Nat.add_le_add_right h _
    _ = _ := by ring

end SharpLN.SmoothSA
