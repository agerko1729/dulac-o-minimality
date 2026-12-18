module

public import SharpLN.Flags
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic

@[expose] public section

/-!
# Bounds on the signed terms of Lemma 2.1

The input of `top_le` is a pointwise identity. Applying it to current densities
requires an independent passage from the weak identity to densities.
-/

namespace SharpLN.Flags

open scoped BigOperators

set_option autoImplicit false

variable {ι : Type*} [Fintype ι] (a : ι → ι → ℝ)

/-- The format bound in Lemma 2.1 controls the row norm by `P²`. -/
theorem row_bound (P : ℝ) (hnum : (Fintype.card ι : ℝ) ≤ P)
    (ha : ∀ s t, |a s t| ≤ P) (s : ι) :
    ∑ t, |a s t| ≤ P^2 := by
  calc
    ∑ t, |a s t| ≤ ∑ _t : ι, P := Finset.sum_le_sum (fun t _ => ha s t)
    _ = (Fintype.card ι : ℝ) * P := by simp
    _ ≤ P^2 := by rw [pow_two]; exact mul_le_mul_of_nonneg_right hnum ((Nat.cast_nonneg _).trans hnum)

/-- No bound on a term is needed when any of its incidences vanishes. -/
theorem abs_flagSum_le (C A : ℝ) (hC : 0 ≤ C) (hA : 0 ≤ A)
    (hrow : ∀ s, ∑ t, |a s t| ≤ C) (n : ℕ) (s : ι) (T : List ι → ι → ℝ)
    (hT : ∀ p z, p.length = n → Incident a s p z → |T p z| ≤ A) :
    |flagSum a n s T| ≤ C^n * A := by
  induction n generalizing s T with
  | zero => simpa only [flagSum, pow_zero, one_mul] using hT [] s rfl rfl
  | succ n ih =>
    rw [flagSum]
    calc
      |∑ t, a s t • flagSum a n t (prepend t T)| ≤
          ∑ t, |a s t • flagSum a n t (prepend t T)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ t, |a s t| * (C^n * A) := by
        apply Finset.sum_le_sum
        intro t _
        by_cases ha : a s t = 0
        · simp only [ha, zero_smul, abs_zero, zero_mul, le_refl]
        · rw [smul_eq_mul, abs_mul]
          refine mul_le_mul_of_nonneg_left (ih t (prepend t T) ?_) (abs_nonneg _)
          intro p z hn hp
          exact hT (t :: p) z (congrArg Nat.succ hn) ⟨ha, hp⟩
      _ = (∑ t, |a s t|) * (C^n * A) := (Finset.sum_mul _ _ _).symm
      _ ≤ C^(n+1) * A := by
        rw [pow_succ', mul_assoc]
        exact mul_le_mul_of_nonneg_right (hrow s) (mul_nonneg (pow_nonneg hC _) hA)

/-- Isolate the top term of a vanishing signed sum and bound it by the
nonempty flags. In particular, rank loss at an intermediate stratum is
not a reason for removing flags through it. -/
theorem top_le (P : ℝ) (hnum : (Fintype.card ι : ℝ) ≤ P) (ha : ∀ s t, |a s t| ≤ P)
    (k : ℕ) (s : ι) (T : List ι → ι → ℝ) (A : ℕ → ℝ) (hA : ∀ j, 0 ≤ A j)
    (hzero : ∑ j ∈ Finset.range (k+1), flagSum a j s T = 0)
    (hT : ∀ p z, 0 < p.length → p.length ≤ k → Incident a s p z →
      |T p z| ≤ A (k - p.length)) :
    |T [] s| ≤ ∑ j ∈ Finset.range k, P^(2*(j+1)) * A (k-(j+1)) := by
  rw [Finset.sum_range_succ'] at hzero
  change (∑ j ∈ Finset.range k, flagSum a (j+1) s T) + T [] s = 0 at hzero
  rw [eq_neg_of_add_eq_zero_right hzero, abs_neg]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro j hj
  rw [pow_mul]
  refine abs_flagSum_le a (P^2) _ (sq_nonneg P) (hA _) (row_bound a P hnum ha)
    (j+1) s T ?_
  intro p z he hp
  have hj' := Finset.mem_range.mp hj
  rw [← he]
  exact hT p z (by omega) (by omega) hp

end SharpLN.Flags
