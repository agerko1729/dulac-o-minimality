module

public import PeriodGeometry.Flow
public import PeriodGeometry.Cover
public import PeriodGeometry.Rectified

@[expose] public section

/-!
# The integer pole shift

The right action that undoes monodromy has logarithms
`t·I - Lᵢ`. The integer shift contributes just the t-th power of
the product of the punctured coordinates.
-/

noncomputable section

set_option autoImplicit false

open Matrix SharpLN.LN

namespace SharpPeriods.Exponential

variable {n s r l : ℕ}

def shifted (t : ℕ) (M : Fin s → Mat r) (i : Fin s) := (t : ℂ) • (1 : Mat r) - M i

theorem Commuting.shifted {M : Fin s → Mat r} (hc : Commuting M) (t : ℕ) :
    Commuting (shifted t M) := by
  intro i j
  have h (X : Mat r) : Commute ((t : ℂ) • (1 : Mat r)) X := (Commute.one_left _).smul_left _
  exact (h _).sub_left ((h _).symm.sub_right (hc i j))

theorem mul_shifted (M : Fin s → Mat r) (Y : Boxes.Rect l r) (j : Fin n) (t : ℕ) :
    Y * extend (shifted t M) j = Boxes.rightTerm t M Y j := by
  unfold extend Boxes.rightTerm
  split
  · rw [shifted, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one]
  · simp

def pole (h : s ≤ n) (z : Space n) : ℂ := ∏ i : Fin s, z (Fin.castLE h i)

theorem pole_proj (h : s ≤ n) (w : Space n) :
    pole h (Boxes.Cover.proj s w) = Complex.exp (∑ i : Fin s, w (Fin.castLE h i)) := by
  unfold pole
  rw [Complex.exp_sum]
  exact Finset.prod_congr rfl fun i _ => by simp [Boxes.Cover.proj, i.isLt]

theorem pole_singular (h : s ≤ n) {z : Space n} (hz : z ∉ Boxes.Cover.regular n s) :
    pole h z = 0 := by
  simp only [Boxes.Cover.regular, Set.mem_ofPred_eq, not_forall, not_ne_iff] at hz
  obtain ⟨j, hj, he⟩ := hz
  exact Finset.prod_eq_zero (Finset.mem_univ (⟨j.val,hj⟩ : Fin s)) he

theorem pole_continuous (h : s ≤ n) : Continuous (pole h) := by unfold pole; fun_prop

theorem exp_plus_scalar (u : ℂ) (L : Mat r) :
    NormedSpace.exp (u • 1 + L) = Complex.exp u • NormedSpace.exp L := by
  rw [Matrix.exp_add_of_commute _ _ ((Commute.one_left _).smul_left _),
    scalar_exp, smul_mul_assoc, one_mul]

theorem flow_shifted (h : s ≤ n) (M : Fin s → Mat r) (w : Space n) (t : ℕ) :
    flow h (shifted t M) w = (pole h (Boxes.Cover.proj s w))^t • flow h M (-w) := by
  have he : weighted h (shifted t M) w =
      ((t : ℂ) * ∑ i : Fin s, w (Fin.castLE h i)) • 1 + weighted h M (-w) := by
    simp only [weighted, shifted, smul_add, smul_neg, smul_smul, Pi.neg_apply, neg_smul, sub_eq_add_neg,
      Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_smul]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by rw [mul_comm]
  rw [pole_proj, flow, he, exp_plus_scalar, Complex.exp_nat_mul]
  rfl

theorem commute_shift_cancel (h : s ≤ n) (M : Fin s → Mat r) (hm : Commuting M)
    {w w' : Space n} (he : Boxes.Cover.proj s w' = Boxes.Cover.proj s w) (t : ℕ) :
    flow h M (w'-w) * flow h (shifted t M) w' = flow h (shifted t M) w := by
  rw [flow_shifted, flow_shifted, he, Matrix.mul_smul, ← flow_add h M hm,
    show w'-w + -w' = -w by abel]

theorem undo_shift (u : ℂ) (L : Mat r) (t : ℕ) :
    NormedSpace.exp ((-u) • ((t : ℂ) • 1 - L)) =
      ((Complex.exp u)⁻¹)^t • NormedSpace.exp (u • L) := by
  have he : (-u) • ((t : ℂ) • 1 - L) = ((t : ℂ)*(-u)) • 1 + u • L := by
    rw [smul_sub, smul_smul, mul_comm (-u), neg_smul, sub_neg_eq_add]
  rw [he, exp_plus_scalar, Complex.exp_nat_mul, Complex.exp_neg]

end SharpPeriods.Exponential
