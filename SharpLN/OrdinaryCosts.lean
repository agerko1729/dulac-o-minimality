module

public import SharpLN.AnnularRecursion
public import SharpLN.FlagThreshold

@[expose] public section

/-!
# Angle and degree budgets in the real reduction

A single tolerance works for every dimension up to twice
the original format. Polynomial powers are enlarged to
absorb the finite number of projections and pieces.
-/

namespace SharpLN.Ordinary

open AnnularRecursion FlagRecursion

noncomputable section

set_option autoImplicit false

def peak (e : ℕ → ℕ → ℕ) (B : ℕ) :=
  runningMax (fun n => e (Nat.unpair n).1 (Nat.unpair n).2) (Nat.pair (4*B) (4*B))

theorem peak_primrec {e : ℕ → ℕ → ℕ} (he : Primrec₂ e) : Primrec (peak e) := by
  have ha : Primrec (fun n : ℕ => e (Nat.unpair n).1 (Nat.unpair n).2) :=
    he.comp (Primrec.fst.comp Primrec.unpair) (Primrec.snd.comp Primrec.unpair)
  have hb : Primrec (fun B : ℕ => 4*B) := Primrec.nat_mul.comp (.const _) .id
  exact (runningMax_primrec ha).comp (Primrec₂.natPair.comp hb hb)

theorem le_peak (e : ℕ → ℕ → ℕ) {m q B : ℕ} (hm : m ≤ 4*B) (hq : q ≤ 4*B) :
    e m q ≤ peak e B := by
  have hl : StrictMono (fun x => Nat.pair x q) := fun _ _ h => Nat.pair_lt_pair_left q h
  have hr : StrictMono (Nat.pair (4*B)) := fun _ _ h => Nat.pair_lt_pair_right _ h
  have h := le_runningMax (fun n => e (Nat.unpair n).1 (Nat.unpair n).2)
    ((hl.monotone hm).trans (hr.monotone hq))
  simpa [peak] using h

def denominator (B : ℕ) := 2^(2*B)

def tolerance (B : ℕ) := 2*B * inverseThreshold (2*B) (denominator B)

def inclination (B : ℕ) := 1 / (denominator B : ℝ)

theorem tolerance_primrec : Primrec tolerance := by
  have hp : Primrec₂ (fun x y : ℕ => x ^ y) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  have hb : Primrec (fun B : ℕ => 2*B) := Primrec.nat_mul.comp (.const _) .id
  exact Primrec.nat_mul.comp hb (inverseThreshold_primrec.comp hb (hp.comp (.const _) hb))

theorem inclination_bounds (B : ℕ) : 0 < inclination B ∧ inclination B ≤ 1 := by
  have h : 1 ≤ denominator B := Nat.one_le_pow _ _ (by decide)
  unfold inclination
  exact ⟨one_div_pos.mpr (by exact_mod_cast h), div_le_self zero_le_one (by exact_mod_cast h)⟩

theorem tolerance_bound {B k : ℕ} (hk : k ≤ 2*B) :
    2*B / (tolerance B + 1 : ℝ) ≤ threshold k (inclination B) := by
  have hd : 0 < denominator B := by unfold denominator; positivity
  have hb : 0 < inverseThreshold (2*B) (denominator B) := by
    unfold inverseThreshold
    exact Nat.mul_pos (by positivity) (total_pos _)
  refine le_trans ?_ (threshold_lower hk hd le_rfl)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  simp only [tolerance, Nat.cast_mul, Nat.cast_ofNat, one_mul]
  linarith

theorem price_add (d a : ℕ) : (d+2)^a + 2 ≤ (d+2)^(a+2) := by
  have h : 1 ≤ (d+2)^a := Nat.one_le_pow _ _ (by omega)
  rw [pow_add]
  calc
    _ ≤ (d+2)^a * 4 := by omega
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (show 2 ≤ d+2 by omega) 2)

theorem cover_cost (d a e : ℕ) :
    (d+2)^a * ((d+2)^a + 2)^e ≤ (d+2)^(a + (a+2)*e) := by
  rw [pow_add, pow_mul]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (price_add d a) _)

end
end SharpLN.Ordinary
