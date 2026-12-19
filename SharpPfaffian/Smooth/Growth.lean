module

public import SharpPfaffian.Smooth.MotionTests
public import SharpPfaffian.Smooth.PieceTest

@[expose] public section

/-!
# Dimension-only costs for the stratification

One descent step adds to the format and multiplies one plus
the degree by a factor independent of the base expansion.
-/

set_option autoImplicit false

noncomputable section

namespace SharpLN.Extension

open SharpLN.LN SharpLN.Filtration SharpLN.Presentation Set

namespace Smooth

def choices (m : ℕ) := (m+1)^m * 2^flagCount m

theorem choices_bound {k m : ℕ} (h : k ≤ m) :
    Fintype.card ((Fin k ↪ Fin m) × Color m) ≤ choices m := by
  classical
  have he : Fintype.card (Fin k ↪ Fin m) ≤ m^k := by
    simpa only [Fintype.card_fun, Fintype.card_fin] using
      Fintype.card_le_of_injective (fun i : Fin k ↪ Fin m => (i : Fin k → Fin m))
        (fun _ _ hh => DFunLike.coe_injective hh)
  have hx := (Nat.pow_le_pow_left (Nat.le_succ m) k).trans
    (Nat.pow_le_pow_right (by omega : 0 < m+1) h)
  rw [Fintype.card_prod, Fintype.card_finset, flag_card]
  exact Nat.mul_le_mul_right _ (he.trans hx)

def width (m : ℕ) := m + pieceWeight m (colorWeight m)

def gain (m : ℕ) := 3 + (choices m + 1)*(width m + 1)

theorem gain_ge (m : ℕ) : choices m ≤ gain m ∧ width m + 1 ≤ gain m ∧ 3 ≤ gain m := by
  unfold gain
  have h := Nat.le_mul_of_pos_right (choices m + 1) (show 0 < width m+1 by omega)
  have h' := Nat.le_mul_of_pos_left (width m + 1) (show 0 < choices m+1 by omega)
  omega

private theorem pow_pr : Primrec₂ (fun x y : ℕ => x^y) :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

theorem gain_primrec : Primrec gain := by
  have hs : Primrec sheetWeight := Primrec.nat_mul.comp (.const _) (pow_pr.comp .succ (.const 2))
  have hf : Primrec flagCount := Primrec.nat_mul.comp .succ
    (Primrec.nat_mul.comp (pow_pr.comp (.const 2) .id) .id)
  have hc : Primrec choices :=
    Primrec.nat_mul.comp (pow_pr.comp .succ .id) (pow_pr.comp (.const 2) hf)
  have hw : Primrec colorWeight := Primrec.nat_mul.comp hf (Primrec.nat_mul.comp (.const _) hs)
  have ht : Primrec (fun n => 2 + (sheetWeight n + colorWeight n)) :=
    Primrec.nat_add.comp (.const _) (Primrec.nat_add.comp hs hw)
  have hn : Primrec (fun n => Test.nearWeight n (2 + (sheetWeight n + colorWeight n))) :=
    Primrec.succ.comp (Primrec.nat_add.comp (.const 3)
      (Primrec.nat_add.comp (Primrec.nat_add.comp (.const 4) ht) .id))
  have hp : Primrec width := Primrec.nat_add.comp .id (Primrec.nat_add.comp (.const 2) hn)
  exact Primrec.nat_add.comp (.const _) (Primrec.nat_mul.comp (Primrec.succ.comp hc) (Primrec.succ.comp hp))

theorem gain_mono : Monotone gain := by
  intro a b hab
  unfold gain choices width pieceWeight Test.nearWeight colorWeight sheetWeight flagCount
  gcongr
  omega

/-- An upper bound for an entire descent, allowing the arity
enlargement needed for the zero row kernels. -/
def partitionRate (F : ℕ) := 2*F + (F+1)*gain F + (gain F)^(F+1) + 2

theorem partitionRate_primrec : Primrec partitionRate := by
  have hp := gain_primrec
  exact Primrec.nat_add.comp (Primrec.nat_add.comp
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (.const 2) .id) (Primrec.nat_mul.comp .succ hp))
    (pow_pr.comp hp .succ)) (.const 2)

theorem partitionRate_mono : Monotone partitionRate := by
  intro a b hab
  have hf := gain_mono hab
  have hp := gain_ge a
  unfold partitionRate
  gcongr
  omega

end Smooth

end SharpLN.Extension
