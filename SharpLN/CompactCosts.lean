module

public import SharpLN.CompactSources
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Effective degree bounds for intersections of compact limits (§7.1)

The input exponent controls components of whole compact sources.
The output exponent depends only on the format and that exponent
at twice the format.
-/

namespace SharpLN.Presentation

open LN Filtration Set

set_option autoImplicit false

variable {R : Blocks} {E : ℕ → ℕ} {n F D : ℕ}

theorem product_degree (D : ℕ) : productDegree D (D+D) + 1 ≤ (D+2)^4 := by
  unfold productDegree
  nlinarith [Nat.zero_le (D^3), Nat.zero_le (D^4)]

theorem cut_degree (a b e : ℕ) (h : a ≤ b) : cutDegree a b ((b+2)^e) ≤ (b+2)^(e+2) := by
  have hm : 1 ≤ (b+2)^e := Nat.one_le_pow _ _ (by omega)
  let M := (b+2)^e
  have h₁ : M*(b+1)+1 ≤ M*(b+2) := by
    rw [show b+2 = b+1+1 by omega, Nat.mul_add, mul_one]
    exact Nat.add_le_add_left hm _
  have h₂ : 1 ≤ M*(b+2) := le_trans hm (Nat.le_mul_of_pos_right _ (by omega))
  calc
    cutDegree a b ((b+2)^e) ≤ a*(M*(b+2))+M*(b+2) :=
      Nat.add_le_add (Nat.mul_le_mul_left a h₁) h₂
    _ = (a+1)*(M*(b+2)) := by rw [Nat.add_mul, one_mul]
    _ ≤ (b+2)*(M*(b+2)) := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by rw [pow_add, pow_two]; exact mul_left_comm _ _ _

private theorem format_overhead (D F : ℕ) :
    productDegree D (D+D) + (2*F+2) + 2 ≤ (D+2)^(4+(2*F+4)) := by
  have hl : 2*F+4 ≤ (D+2)^(2*F+4) :=
    Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) _)
  have ha := product_degree D
  have hb : 1 ≤ (D+2)^4 := Nat.one_le_pow _ _ (by omega)
  rw [pow_add]
  exact le_trans (by nlinarith) (Nat.mul_le_mul_left ((D+2)^4) hl)

def interExponent (E : ℕ → ℕ) (F : ℕ) := (4+(2*F+4)) * (E (F+F)+2)

theorem interExponent_primrec (he : Primrec E) : Primrec (interExponent E) :=
  Primrec.nat_mul.comp
    (Primrec.nat_add.comp (.const 4) (Primrec.nat_add.comp
      (Primrec.nat_mul.comp (.const 2) .id) (.const 4)))
    (Primrec.nat_add.comp (he.comp (Primrec.nat_add.comp .id .id)) (.const 2))

theorem inter_degree (E : ℕ → ℕ) (F D : ℕ) : interDegree E F D ≤ (D+2)^interExponent E F := by
  unfold interDegree interExponent
  rw [pow_mul]
  exact (cut_degree _ _ _ (Nat.le_add_right _ _)).trans (Nat.pow_le_pow_left (format_overhead D F) _)

theorem SourceEstimate.inter_bound (h : SourceEstimate R E) {K L : Compact n} (hn : n ≤ F)
    (hK : K ∈ family (sources R) n F D) (hL : L ∈ family (sources R) n F D) :
    K ⊓ L ∈ family (sources R) n (F+F) ((D+2)^interExponent E F) :=
  family_mono le_rfl (inter_degree E F D) (h.inter hn hK hL)

end SharpLN.Presentation
