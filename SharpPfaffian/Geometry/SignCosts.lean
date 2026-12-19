module

public import SharpPfaffian.Geometry.SignPatches
public import SharpLN.DistanceLevels
public import SharpLN.ArityCosts

@[expose] public section

/-!
# Polynomial cost of rank strata for all triangular prefixes

Use the estimates of `SharpLN.ContactPrices` with the larger
partition exponent for simultaneous prefixes.
-/

namespace SharpLN.Triangular

open Presentation Arity AnnularRecursion

set_option autoImplicit false

def rankBudget (F : ℕ) := runningMax (fun m => pairPower m + patchPower m) F + 1

theorem rankBudget_primrec : Primrec rankBudget :=
  Primrec.succ.comp (runningMax_primrec (Primrec.nat_add.comp pairPower_primrec patchPower_primrec))

theorem rankBudget_mono : Monotone rankBudget :=
  monotone_nat_of_le_succ fun _ => Nat.succ_le_succ (le_max_right _ _)

def chargedPower (F : ℕ) := (F+4)*rankBudget F

def stratumPower (F : ℕ) := (chargedPower F+4)*rankBudget F

theorem stratumPower_primrec : Primrec stratumPower := by
  have h : Primrec chargedPower :=
    Primrec.nat_mul.comp (Primrec.nat_add.comp .id (.const _)) rankBudget_primrec
  exact Primrec.nat_mul.comp (Primrec.nat_add.comp h (.const _)) rankBudget_primrec

theorem stratumPower_mono : Monotone stratumPower := by
  have h : Monotone chargedPower := fun _ _ h => Nat.mul_le_mul (Nat.add_le_add_right h _) (rankBudget_mono h)
  exact fun _ _ hi => Nat.mul_le_mul (Nat.add_le_add_right (h hi) _) (rankBudget_mono hi)

theorem stratum_cost {m F : ℕ} (hm : m ≤ F) (D : ℕ) :
    let C := (D+F+1+2)^patchPower m
    let M := (D+2)^stratumPower F
    D+(m+C) ≤ M ∧ distanceCost m (D+(m+C)+C) ≤ M := by
  let b := D+2
  let r := rankBudget F
  let p := chargedPower F
  let C := (D+F+1+2)^patchPower m
  have hb : 2 ≤ b := by unfold b; omega
  have hp : 0 < r := Nat.succ_pos _
  have hq : F+4 ≤ p := Nat.le_mul_of_pos_right _ hp
  have ha : pairPower m + patchPower m ≤ r :=
    (le_runningMax (fun m => pairPower m + patchPower m) hm).trans (Nat.le_succ _)
  have h₁ : D+F+1+2 ≤ b^(F+4) := by
    have h := index_le_power hb (F+3)
    have hd := Nat.mul_le_mul_right b h
    change (F+3+1)*b ≤ b^(F+3)*b at hd
    rw [← pow_succ] at hd
    refine le_trans ?_ hd
    unfold b
    nlinarith [Nat.zero_le (F*D)]
  have h₂ : C ≤ b^p :=
    (Nat.pow_le_pow_left h₁ _).trans ((Nat.pow_le_pow_right (by positivity)
      (show patchPower m ≤ r by omega)).trans_eq (pow_mul _ _ _).symm)
  have hd : D+F+1+2 ≤ b^p := h₁.trans (power_le hb hq)
  have hc : D+(m+C)+C+(2*m+2)+2 ≤ b^(p+4) := by
    have hl := Nat.mul_le_mul_left (b^p) (show 16 ≤ b^4 from Nat.pow_le_pow_left hb 4)
    rw [← pow_add] at hl
    omega
  have hu : b^(p+4) ≤ b^stratumPower F := power_le hb (Nat.le_mul_of_pos_right _ hp)
  refine ⟨(show D+(m+C) ≤ b^(p+4) by omega).trans hu,?_⟩
  change (D+(m+C)+C+(2*m+2)+2)^pairPower m ≤ b^((p+4)*r)
  rw [pow_mul]
  exact (Nat.pow_le_pow_left hc _).trans (Nat.pow_le_pow_right (by positivity) (by omega))

end SharpLN.Triangular
