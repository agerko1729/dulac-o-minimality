module

public import SharpLN.OrdinaryReturn
public import SharpLN.OrdinaryTests

@[expose] public section

/-!
# Degree of an ordinary transverse sample

The compact support, its polynomial matrix and the test
conditions have a combined budget affine in the test degree.
-/

namespace SharpLN.Ordinary

noncomputable section

set_option autoImplicit false

def charge (B D d : ℕ) := D + (2*B*(4*B)+B+1) + (2*B+1 + (d+2*B*(d+B)))

def cost (B D : ℕ) := charge B D 1 + 3

theorem cost_primrec : Primrec₂ cost := by
  have hb : Primrec (fun v : ℕ × ℕ => 2*v.1) := Primrec.nat_mul.comp (.const _) .fst
  have h₁ : Primrec (fun v : ℕ × ℕ => 2*v.1*(4*v.1)+v.1+1) :=
    Primrec.succ.comp (Primrec.nat_add.comp
      (Primrec.nat_mul.comp hb (Primrec.nat_mul.comp (.const _) .fst)) .fst)
  have h₂ : Primrec (fun v : ℕ × ℕ => 2*v.1+1 + (1+2*v.1*(1+v.1))) :=
    Primrec.nat_add.comp (Primrec.succ.comp hb)
      (Primrec.nat_add.comp (.const _) (Primrec.nat_mul.comp hb (Primrec.nat_add.comp (.const _) .fst)))
  exact (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_add.comp .snd h₁) h₂) (.const 3)).to₂

theorem charge_bound (B D d : ℕ) : charge B D d + 2 ≤ (d+2)^cost B D := by
  let a := charge B D 1 + 2
  have ha : charge B D 0 + 2 ≤ a := by unfold a charge; gcongr <;> omega
  have hb : 1+2*B ≤ a := by unfold a charge; omega
  have hc : a ≤ (d+2)^a := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) _)
  change _ ≤ (d+2)^(a+1)
  rw [pow_succ]
  calc
    _ = (1+2*B)*d + (charge B D 0 + 2) := by unfold charge; ring
    _ ≤ a*d + a := Nat.add_le_add (Nat.mul_le_mul_right _ hb) ha
    _ ≤ a*(d+2) := by rw [mul_add]; omega
    _ ≤ _ := Nat.mul_le_mul_right _ hc

end
end SharpLN.Ordinary
