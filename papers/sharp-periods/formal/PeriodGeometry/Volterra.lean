module

public import PeriodGeometry.MatrixExp
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

/-!
# Factorial bounds on the iterated integrals

This estimate applies both to construction by successive
integration and to uniqueness for the homogeneous equation.
-/

noncomputable section

set_option autoImplicit false

open Matrix Set MeasureTheory Filter
open SharpPeriods.Exponential

namespace SharpPeriods.Horizontal

variable {r : ℕ}

def weight (B V : ℝ) (k : ℕ) := B^k / k.factorial * V

theorem summable_weight (B V : ℝ) : Summable (weight B V) :=
  (Real.summable_pow_div_factorial B).mul_right V

theorem weight_nonneg {B V : ℝ} (hb : 0 ≤ B) (hv : 0 ≤ V) (k : ℕ) : 0 ≤ weight B V k := by
  unfold weight
  positivity

theorem action_le {A : Mat r} {v : Fin r → ℂ} {B V : ℝ} (hb : 0 ≤ B)
    (hA : ∀ i j, ‖A i j‖ ≤ B) (hv : ∀ i, ‖v i‖ ≤ V) (i : Fin r) :
    ‖(A *ᵥ v) i‖ ≤ r * B * V := by
  unfold mulVec dotProduct
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin r, B * V := Finset.sum_le_sum fun j _ => by
      rw [norm_mul]
      exact mul_le_mul (hA _ _) (hv _) (norm_nonneg _) hb
    _ = _ := by simp [mul_assoc]

private theorem integrated_weight (B V t : ℝ) (k : ℕ) :
    (∫ u in 0..t, B * weight B V k * u^k) = weight B V (k+1) * t^(k+1) := by
  rw [intervalIntegral.integral_const_mul,integral_pow,zero_pow (by omega : k+1 ≠ 0),sub_zero]
  unfold weight
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ B]
  simp only [div_eq_mul_inv,_root_.mul_inv_rev]
  ring

theorem successive_bound {A : ℝ → Mat r} {X : ℕ → ℝ → Fin r → ℂ} {B V : ℝ}
    (hb : 0 ≤ B) (hA : ∀ t ∈ Icc 0 1, ∀ i j, ‖A t i j‖ ≤ B)
    (hX : ∀ t ∈ Icc 0 1, ∀ i, ‖X 0 t i‖ ≤ V)
    (he : ∀ k t, t ∈ Icc 0 1 → ∀ i, X (k+1) t i = ∫ u in 0..t, (A u *ᵥ X k u) i) :
    ∀ k t, t ∈ Icc 0 1 → ∀ i, ‖X k t i‖ ≤ weight (r*B) V k * t^k := by
  intro k
  induction k with
  | zero => simpa [weight] using hX
  | succ k ih =>
    intro t ht i
    rw [he k t ht i,← integrated_weight]
    apply intervalIntegral.norm_integral_le_of_norm_le ht.1
    · filter_upwards [] with u hu
      have hu' : u ∈ Icc (0 : ℝ) 1 := ⟨hu.1.le,hu.2.trans ht.2⟩
      simpa only [mul_assoc] using action_le hb (hA u hu') (ih u hu') i
    · exact (continuous_const.mul (continuous_id.pow k)).intervalIntegrable _ _

theorem sum_action (A : Mat r) {w : ℕ → Fin r → ℂ} {v : Fin r → ℂ}
    (h : ∀ j, HasSum (fun k => w k j) (v j)) (i : Fin r) :
    HasSum (fun k => (A *ᵥ w k) i) ((A *ᵥ v) i) := by
  unfold mulVec dotProduct
  exact hasSum_sum fun j _ => (h j).mul_left (A i j)

theorem sum_line {f : ℕ → ℝ → ℂ} {g : ℝ → ℂ} {b : ℕ → ℝ}
    (hf : ∀ k, ContinuousOn (f k) (Icc 0 1)) (hb : Summable b)
    (hn : ∀ k t, t ∈ Icc 0 1 → ‖f k t‖ ≤ b k)
    (hh : ∀ t ∈ Icc 0 1, HasSum (fun k => f k t) (g t)) :
    HasSum (fun k => ∫ u in 0..1, f k u) (∫ u in 0..1, g u) := by
  simp only [intervalIntegral.integral_of_le zero_le_one,← integral_Icc_eq_integral_Ioc]
  have := isFiniteMeasure_restrict.mpr (isCompact_Icc.measure_lt_top (μ := volume)
    (K := Icc (0 : ℝ) 1)).ne
  exact hasSum_integral_of_dominated_convergence (fun k _ => b k)
    (fun k => (hf k).aestronglyMeasurable measurableSet_Icc)
    (fun k => (ae_restrict_mem measurableSet_Icc).mono (fun t ht => hn k t ht))
    (Eventually.of_forall fun _ => hb) (integrable_const _)
    ((ae_restrict_mem measurableSet_Icc).mono (fun t ht => hh t ht))

end SharpPeriods.Horizontal