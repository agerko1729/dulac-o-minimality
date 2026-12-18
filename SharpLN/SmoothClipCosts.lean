module

public import SharpLN.SmoothWordCount
public import SharpLN.SmoothClipping

@[expose] public section

/-!
# A common polynomial budget for faces and words

The chamber count and the sign descriptions of the
child problems fit inside one primitive-recursive
increase of the clipping exponent.
-/

namespace SharpLN.SmoothSA

set_option autoImplicit false

def clipPower (a : ℕ → ℕ → ℕ) (m q : ℕ) :=
  (a m q + q + 4) + (a m q+2)*(q+q+Delineation.patchExponent m)

theorem clipPower_primrec {a : ℕ → ℕ → ℕ} (ha : Primrec₂ a) : Primrec₂ (clipPower a) :=
  Primrec.nat_add.comp₂ (Primrec.nat_add.comp₂ (Primrec.nat_add.comp₂ ha .right) (.const 4))
    (Primrec.nat_mul.comp₂ (Primrec.nat_add.comp₂ ha (.const 2))
      (Primrec.nat_add.comp₂ (Primrec.nat_add.comp₂ .right .right) (Delineation.patchExponent_primrec.comp₂ .left)))

variable {m k q M D N : ℕ} (a : ℕ → ℕ → ℕ)

theorem face_price (hk : k ≤ q) (hM : M ≤ (D+2)^a m q) (hN : N ≤ M) :
    faceCost D k M N ≤ (D+2)^clipPower a m q := by
  let u := a m q+q+1
  let T := (D+2)^u
  have hd : D ≤ T := price_up _ (by unfold u; omega)
  have hq : q ≤ T := (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (show 2 ≤ D+2 by omega) _)).trans
    (Nat.pow_le_pow_right (by omega) (by unfold u; omega))
  have hu : M ≤ T := hM.trans (Nat.pow_le_pow_right (by omega) (by unfold u; omega))
  have he : 5 ≤ (D+2)^3 := (by decide : 5 ≤ 2^3).trans (Nat.pow_le_pow_left (by omega) _)
  calc
    _ ≤ T*5 := by unfold faceCost; omega
    _ ≤ T*(D+2)^3 := Nat.mul_le_mul_left _ he
    _ = (D+2)^(u+3) := (pow_add _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by unfold u clipPower; omega)

theorem word_price (hk : k ≤ q) (hM : M ≤ (D+2)^a m q) :
    (k+1)*wordCost m k M ≤ (D+2)^clipPower a m q := by
  have hq : k+1 ≤ (D+2)^(a m q+q+4) :=
    ((Nat.succ_le_of_lt Nat.lt_two_pow_self).trans (Nat.pow_le_pow_left (show 2 ≤ D+2 by omega) _)).trans
      (Nat.pow_le_pow_right (by omega) (by omega))
  rw [clipPower,pow_add]
  apply Nat.mul_le_mul hq
  refine le_trans ?_ (price_comp D (a m q) (q+q+Delineation.patchExponent m))
  exact (Nat.pow_le_pow_left (Nat.add_le_add_right hM 2) _).trans
    (Nat.pow_le_pow_right (by positivity) (by omega))

end SharpLN.SmoothSA
