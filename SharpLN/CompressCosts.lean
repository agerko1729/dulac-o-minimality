module

public import SharpLN.CompressLeaves
public import SharpLN.CompressCylinders
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Degree majorants for compactified leaves and cylinders (§9.2)
-/

namespace SharpLN.Presentation

open LN Filtration Set

set_option autoImplicit false

variable {E : ℕ → ℕ}

def atomExponent (E : ℕ → ℕ) (F : ℕ) := (11*F+13) * (E (F+F)+2)

theorem atomExponent_primrec (hE : Primrec E) : Primrec (atomExponent E) :=
  Primrec.nat_mul.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp (.const 11) .id) (.const 13))
    (Primrec.nat_add.comp (hE.comp (Primrec.nat_add.comp .id .id)) (.const 2))

theorem atomExponent_mono (hE : Monotone E) : Monotone (atomExponent E) :=
  fun _ _ h => Nat.mul_le_mul (Nat.add_le_add_right (Nat.mul_le_mul_left 11 h) 13)
    (Nat.add_le_add_right (hE (Nat.add_le_add h h)) 2)

theorem atom_degree (E : ℕ → ℕ) (F D : ℕ) : atomDegree E F D ≤ (D+2)^atomExponent E F := by
  let B := mappedDegree F (D+2*F+3)
  have hl : 11*F+12 ≤ (D+2)^(11*F+12) :=
    Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) _)
  have hB : B+2 ≤ (D+2)^(11*F+13) := by
    rw [show 11*F+13 = 11*F+12+1 by omega, pow_succ]
    refine le_trans ?_ (Nat.mul_le_mul_right _ hl)
    unfold B mappedDegree
    nlinarith
  have hp : 1 ≤ (B+2)^E (F+F) := Nat.one_le_pow _ _ (by omega)
  calc
    atomDegree E F D ≤ (B+2)^E (F+F) * (B+3) := by
      change (B+2)^E (F+F)*(B+1)+1+1 ≤ _
      rw [show B+3 = B+1+2 by omega, Nat.mul_add _ (B+1) 2]
      omega
    _ ≤ (B+2)^(E (F+F)+2) := by
      rw [pow_add]
      exact Nat.mul_le_mul_left _ (by nlinarith)
    _ ≤ _ := by unfold atomExponent; rw [pow_mul]; exact Nat.pow_le_pow_left hB _

theorem cylinder_degree (D : ℕ) : cylinderDegree D ≤ (D+2)^57 := by
  have hi : intervalDegree + 2 ≤ (D+2)^13 :=
    (show intervalDegree + 2 ≤ 2^13 by decide).trans (Nat.pow_le_pow_left (by omega) _)
  have hs : D + intervalDegree + 2 ≤ (D+2)^14 := by
    rw [pow_succ]
    refine le_trans ?_ (Nat.mul_le_mul_right _ hi)
    nlinarith
  have h₁ : (D+intervalDegree+2)^4 ≤ (D+2)^56 := by
    rw [show 56 = 14*4 by decide, pow_mul]
    exact Nat.pow_le_pow_left hs _
  have h₂ : D ≤ (D+2)^56 := by
    have hh := Nat.pow_le_pow_right (by omega : 0 < D+2) (show 1 ≤ 56 by decide)
    rw [pow_one] at hh
    omega
  calc
    cylinderDegree D ≤ (D+2)^56+(D+2)^56 := Nat.add_le_add h₂ h₁
    _ ≤ (D+2)^57 := by rw [← mul_two, show 57 = 56+1 by decide, pow_succ (D+2) 56]; exact Nat.mul_le_mul_left _ (by omega)

end SharpLN.Presentation
