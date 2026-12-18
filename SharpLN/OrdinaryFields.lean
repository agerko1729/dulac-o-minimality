module

public import SharpLN.OrdinaryBoxes
public import SharpLN.OrdinaryIdeal
import Mathlib.Algebra.MvPolynomial.Rename

@[expose] public section

/-!
# Horizontal fields with frozen velocity variables

The speed is a fixed small scalar times an independent velocity
variable. Appropriately scaled differentiation in that variable
recovers the original horizontal field exactly.
-/

namespace SharpLN.Ordinary

open MvPolynomial PathPolynomial

noncomputable section

set_option autoImplicit false

variable {σ τ : Type*}

theorem realNorm_rename (k : σ → τ) (p : MvPolynomial σ ℝ) : realNorm (rename k p) ≤ realNorm p := by
  classical
  conv_lhs => rw [as_sum p, map_sum]
  refine (realNorm_sum _ _).trans_eq ?_
  simp only [rename_monomial, realNorm_monomial]
  rfl

theorem diff_sum [Fintype σ] (V : PolyField σ) (T : Finset τ) (p : τ → MvPolynomial σ ℝ) :
    diff V (∑ i ∈ T, p i) = ∑ i ∈ T, diff V (p i) := by
  simp only [diff, map_sum, Finset.sum_mul]
  exact Finset.sum_comm

abbrev Extended (I J : Type) := (I ⊕ J) ⊕ I

namespace LocalGraph

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {a : I → ℝ} {B : ℕ} (H : LocalGraph I J a B)

def liftField (j : I) : PolyField (Extended I J)
  | .inl (.inl k) => C (if j = k then 1 else 0)
  | .inl (.inr k) => rename Sum.inl (H.rule j k)
  | .inr _ => 0

def speed (s : ℝ) : PolyField (Extended I J) :=
  fun k => C s * ∑ j, X (.inr j) * H.liftField j k

def vel (s : ℝ) (j : I) : PolyField (Extended I J)
  | .inl _ => 0
  | .inr k => C (if j = k then s⁻¹ else 0)

omit [DecidableEq J] in
theorem lift_degree (j : I) (k : Extended I J) : (H.liftField j k).totalDegree ≤ B := by
  rcases k with (k | k) | k
  · simp only [liftField, totalDegree_C, Nat.zero_le]
  · exact (totalDegree_rename_le _ _).trans (H.degree _ _)
  · simp [liftField]

omit [DecidableEq J] in
theorem lift_norm (j : I) (k : Extended I J) : realNorm (H.liftField j k) ≤ B * 2^B := by
  have hb : (1 : ℝ) ≤ B := by exact_mod_cast (show 1 ≤ B from le_trans (by omega) H.size)
  have ht : 1 ≤ (B : ℝ) * 2^B := one_le_mul_of_one_le_of_one_le hb (one_le_pow₀ (by norm_num))
  rcases k with (k | k) | k
  · rw [liftField, realNorm_C]
    split <;> simp [ht]
  · exact (realNorm_rename _ _).trans (H.norm _ _)
  · simp [liftField]

omit [DecidableEq J] in
theorem speed_degree (s : ℝ) (k : Extended I J) : (H.speed s k).totalDegree ≤ B+1 := by
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  apply totalDegree_finsetSum_le
  intro j _
  exact (totalDegree_mul _ _).trans (by rw [totalDegree_X, add_comm]; gcongr; exact H.lift_degree _ _)

omit [DecidableEq J] in
theorem speed_norm {s : ℝ} (hs : 0 ≤ s) (k : Extended I J) :
    realNorm (H.speed s k) ≤ s * (2 * B * (B * 2^B)) := by
  refine (realNorm_mul _ _).trans ?_
  rw [realNorm_C, abs_of_nonneg hs]
  apply mul_le_mul_of_nonneg_left _ hs
  refine (realNorm_sum _ _).trans ?_
  have hcard : (Fintype.card I : ℝ) ≤ 2 * B := by exact_mod_cast H.dim_base
  calc
    _ ≤ ∑ _j : I, (B : ℝ) * 2^B := Finset.sum_le_sum fun j _ =>
      (realNorm_mul _ _).trans (by rw [realNorm_X, one_mul]; exact H.lift_norm _ _)
    _ ≤ _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; gcongr

omit [DecidableEq J] in
theorem vel_rename (s : ℝ) (j : I) (p : Pol I J) : diff (vel s j) (rename Sum.inl p) = 0 := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [diff_add, hp, hq]
  | mul_X p k hp => simp [diff_mul, hp, diff_X, vel]

omit [DecidableEq J] in
theorem vel_lift (s : ℝ) (j k : I) (u : Extended I J) :
    diff (vel s j) (H.liftField k u) = 0 := by
  rcases u with (u | u) | u
  · simp only [liftField, diff_C]
  · exact vel_rename s j _
  · simp [liftField]

omit [DecidableEq J] in
theorem vel_bracket {s : ℝ} (hs : s ≠ 0) (j : I) : bracket (vel s j) (H.speed s) = H.liftField j := by
  funext u
  have h : diff (H.speed s) (vel s j u) = 0 := by cases u <;> simp only [vel, diff_C, diff_zero]
  rw [bracket, h, sub_zero, speed, diff_C_mul, diff_sum]
  simp only [diff_mul, diff_X, vel_lift, mul_zero, add_zero]
  rw [Finset.sum_eq_single j]
  · rw [vel, ite_eq_left rfl, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hs, map_one, one_mul]
  · intro k _ hk
    simp [vel, hk.symm]
  · simp

end LocalGraph
end
end SharpLN.Ordinary
