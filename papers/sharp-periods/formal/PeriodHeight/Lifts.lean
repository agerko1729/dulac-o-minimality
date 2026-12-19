module

public import PeriodHeight.Spanning

@[expose] public section

/-!
# Polynomial lifts at points of full row rank

The polynomial numerator works over the entire parameter space.
At a point off the minor it also supplies a pivot based at that
point, so local differentiation of the actual moments applies.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Height

open scoped BigOperators

open SharpPeriods.Connection Finset MvPolynomial Matrix

variable {m d q n : ℕ} (f : Slot m d q → Fin n) (x : Flat.Point n)

def liftNum (i : Key m d q) : Factors m q :=
  build (fun a => eval x (right (table f) a i))

theorem lift_equation (i : Key m d q) :
    balance (poly (read f x)) (liftNum f x i) = eval x (minorPoly f) • units i := by
  refine extract_ext (balanced_degree f x _) (fun j => ?_) ?_
  · exact (totalDegree_smul_le _ _).trans (units_degree _ _)
  · rw [liftNum, ← act]
    funext j
    change (∑ b, eval x (table f j b) * eval x (right (table f) b i)) =
      (eval x (minorPoly f) • units i j.1).coeff j.2.val
    rw [eval_right, coeff_smul]
    change _ = eval x (minorPoly f) * extract _ (units i) j
    rw [extract_units, mul_ite, mul_one, mul_zero]
    rfl

theorem balance_scale (P : Rows m q) (v : Factors m q) (b : ℝ) :
    balance P (b • v) = b • balance P v := by
  simp only [balance, combine, Pi.smul_apply, smul_assoc, Finset.smul_sum]

def based (hx : eval x (minorPoly f) ≠ 0) : Pivot m d q where
  base := read f x
  weights j := (eval x (minorPoly f))⁻¹ • liftNum f x j
  degree _ _ := (totalDegree_smul_le ..).trans (build_degree ..)
  solves j := by
    change balance _ _ = _
    rw [balance_scale, lift_equation, smul_smul, inv_mul_cancel₀ hx, one_smul]

theorem based_regular (hx : eval x (minorPoly f) ≠ 0) :
    read f x ∈ (based f x hx).regular := (based f x hx).regular_base

def keyCount (m d q : ℕ) := Fintype.card (Key m d q)

def columnCount (m d q : ℕ) := Fintype.card (Column m d q)

def minorSize (m d q : ℕ) := detCap (keyCount m d q) (columnCount m d q) (entryCap m d)

def liftSize (m d q : ℕ) := rightCap (keyCount m d q) (columnCount m d q) (entryCap m d)

def deg (m d q : ℕ) := 1 + keyCount m d q * 2

theorem minor_good : Good (minorPoly f) (deg m d q) (minorSize m d q) :=
  (divider_bound (table_good f)).mono (Nat.le_add_left _ _) le_rfl

theorem lifts_good : Entries (right (table f)) (deg m d q) (liftSize m d q) :=
  right_bound (table_good f)

end SharpPeriods.Height
