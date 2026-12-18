module

public import SharpLN.OrdinaryPolynomial
public import SharpLN.PathPolynomial

@[expose] public section

/-!
# Real polynomial coefficient bounds

Control evaluation, first partials and differentiation along
a polynomial vector field without a bound on the number of
distinct monomials.
-/

namespace SharpLN.Ordinary

open MvPolynomial SharpLN.Polynomial

noncomputable section

set_option autoImplicit false

variable {σ τ : Type*} (p q : MvPolynomial σ ℝ)

theorem realNorm_map : realNorm p = norm₁ (map Complex.ofRealHom p) := by
  unfold norm₁ realNorm
  rw [support_map_of_injective p Complex.ofReal_injective]
  simp [coeff_map]

theorem realNorm_nonneg : 0 ≤ realNorm p := Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem realNorm_mul : realNorm (p*q) ≤ realNorm p * realNorm q := by
  rw [realNorm_map, realNorm_map, realNorm_map, map_mul]
  exact norm₁_mul_le _ _

theorem realNorm_add : realNorm (p+q) ≤ realNorm p + realNorm q := by
  rw [realNorm_map, realNorm_map, realNorm_map, map_add]
  exact norm₁_add_le _ _

theorem realNorm_sum (s : Finset τ) (f : τ → MvPolynomial σ ℝ) :
    realNorm (∑ j ∈ s, f j) ≤ ∑ j ∈ s, realNorm (f j) := by
  simp only [realNorm_map, map_sum]
  exact norm₁_sum_le _ _

@[simp] theorem realNorm_zero : realNorm (0 : MvPolynomial σ ℝ) = 0 := by simp [realNorm]

@[simp] theorem realNorm_C (r : ℝ) : realNorm (C r : MvPolynomial σ ℝ) = |r| := by
  simp [realNorm_map]

@[simp] theorem realNorm_X (i : σ) : realNorm (X i : MvPolynomial σ ℝ) = 1 := by simp [realNorm_map]

@[simp] theorem realNorm_monomial (d : σ →₀ ℕ) (a : ℝ) : realNorm (monomial d a) = |a| := by
  simp [realNorm_map, map_monomial]

theorem realNorm_partial (i : σ) : realNorm (pderiv i p) ≤ p.totalDegree * realNorm p := by
  classical
  conv_lhs => rw [as_sum p, map_sum]
  refine (realNorm_sum _ _).trans ?_
  rw [realNorm, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro d hd
  rw [pderiv_monomial, realNorm_monomial, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (d i)), mul_comm]
  exact mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr ((le_degreeOf_of_mem_support i hd).trans (degreeOf_le_totalDegree p i))) (abs_nonneg _)

theorem realNorm_eval {R : ℝ} (hR : 1 ≤ R) {x : σ → ℝ} (hx : ∀ j, |x j| ≤ R) :
    |eval x p| ≤ realNorm p * R ^ p.totalDegree := by
  classical
  rw [eval_eq, realNorm, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d hd => ?_)
  rw [abs_mul, Finset.abs_prod]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  calc
    _ ≤ ∏ j ∈ d.support, R ^ d j := Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun j _ => by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hx j) _
    _ ≤ _ := by
      rw [Finset.prod_pow_eq_pow_sum]
      exact pow_le_pow_right₀ hR (le_totalDegree hd)

theorem realNorm_diff [Fintype σ] (V : σ → MvPolynomial σ ℝ) {M : ℝ}
    (hV : ∀ j, realNorm (V j) ≤ M) :
    realNorm (PathPolynomial.diff V p) ≤ Fintype.card σ * (p.totalDegree * realNorm p * M) := by
  unfold PathPolynomial.diff
  refine (realNorm_sum _ _).trans ?_
  have hp : 0 ≤ (p.totalDegree : ℝ) * realNorm p := mul_nonneg (Nat.cast_nonneg _) (realNorm_nonneg _)
  calc
    _ ≤ ∑ _j : σ, (p.totalDegree : ℝ) * realNorm p * M :=
      Finset.sum_le_sum fun j _ => (realNorm_mul _ _).trans
        (mul_le_mul (realNorm_partial _ _) (hV j) (realNorm_nonneg _) hp)
    _ = _ := by simp

end
end SharpLN.Ordinary
