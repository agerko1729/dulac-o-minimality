module

public import PeriodTransport.Factor
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Regularization and the mass deficit

The error in the logarithmic slope of any one factor, multiplied
by the regularized product, is controlled by the mass deficit.
-/

namespace SharpPeriods.Transport

open Filter Set
open scoped Topology

set_option autoImplicit false

noncomputable section

def eps (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

theorem eps_pos (n : ℕ) : 0 < eps n := by unfold eps; positivity

theorem eps_limit : Tendsto eps atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

theorem error_limit {t : ℝ} (ht : t ≠ 0) :
    Tendsto (fun n => error (eps n) t) atTop (𝓝 0) := by
  have h := eps_limit.div (tendsto_const_nhds.add eps_limit)
    (show t^2 + 0 ≠ 0 by simp [ht])
  rw [zero_div] at h
  exact h

theorem factor_limit (t : ℝ) : Tendsto (fun n => factor (eps n) t) atTop (𝓝 (weight t)) := by
  by_cases h : t = 0
  · subst t; simp [weight,factor,numerator]
  simp_rw [factor_eq (eps_pos _)]
  simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub (error_limit h)).mul_const (weight t)

theorem factor_times (n : ℕ) (t : ℝ) : t * factor (eps n) t ≤ Real.sqrt t := by
  rcases le_or_gt t 0 with h|h
  · simp [factor_zero h,Real.sqrt_nonneg]
  apply (mul_le_mul_of_nonneg_left (factor_range (eps_pos n) t).2 h.le).trans_eq
  rw [weight,← div_eq_mul_inv,div_eq_iff (by positivity)]
  exact (Real.mul_self_sqrt h.le).symm

variable {X : Type*} {q : ℕ} (P : Fin q → X → ℝ)

def density (x : X) := ∏ i, weight (P i x)

def rho (n : ℕ) (x : X) := ∏ i, factor (eps n) (P i x)

def beta (n : ℕ) (i : Fin q) (x : X) := elasticity (eps n) (P i x)

theorem density_nonneg (x : X) : 0 ≤ density P x :=
  Finset.prod_nonneg fun _ _ => weight_nonneg _

theorem rho_range (n : ℕ) (x : X) : rho P n x ∈ Icc 0 (density P x) :=
  ⟨Finset.prod_nonneg fun _ _ => (factor_range (eps_pos n) _).1,
    Finset.prod_le_prod₀ (fun _ _ => (factor_range (eps_pos n) _).1)
      (fun _ _ => (factor_range (eps_pos n) _).2)⟩

theorem rho_limit (x : X) : Tendsto (fun n => rho P n x) atTop (𝓝 (density P x)) :=
  tendsto_finsetProd _ fun _ _ => factor_limit _

theorem rho_zero {x : X} {i : Fin q} (h : P i x ≤ 0) (n : ℕ) : rho P n x = 0 :=
  Finset.prod_eq_zero (Finset.mem_univ i) (factor_zero h)

theorem density_zero {x : X} {i : Fin q} (h : P i x ≤ 0) : density P x = 0 :=
  Finset.prod_eq_zero (Finset.mem_univ i) (by simp [weight,Real.sqrt_eq_zero_of_nonpos h])

theorem rho_error (n : ℕ) (i : Fin q) (x : X) :
    rho P n x * error (eps n) (P i x) ≤ density P x - rho P n x := by
  have h := rho_range P n x
  have he := error_range (eps_pos n) (P i x)
  have hh : rho P n x ≤ (1-error (eps n) (P i x)) * density P x := by
    unfold rho density
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ (fun j => weight (P j x)) (Finset.mem_univ i),
      ← mul_assoc, ← factor_eq (eps_pos n)]
    exact mul_le_mul_of_nonneg_left
      (Finset.prod_le_prod₀ (fun _ _ => (factor_range (eps_pos n) _).1)
        (fun _ _ => (factor_range (eps_pos n) _).2)) (factor_range (eps_pos n) _).1
  linarith [mul_le_mul_of_nonneg_right h.2 he.1]

theorem beta_range (n : ℕ) (i : Fin q) (x : X) :
    -(1/2) ≤ beta P n i x ∧ beta P n i x ≤ 2 :=
  elasticity_range (eps_pos n) _

theorem beta_abs (n : ℕ) (i : Fin q) (x : X) : |beta P n i x| ≤ 2 := by
  obtain ⟨hl,hu⟩ := beta_range P n i x
  exact abs_le.mpr ⟨by linarith,hu⟩

theorem beta_continuous [TopologicalSpace X] {i : Fin q} (hi : Continuous (P i)) (n : ℕ) :
    Continuous (beta P n i) := by
  have he := eps_pos n
  exact continuous_const.add (continuous_const.mul
    (continuous_const.div ((hi.pow 2).add continuous_const) fun _ => by positivity))

theorem rho_smooth [NormedAddCommGroup X] [NormedSpace ℝ X]
    (h : ∀ i, ContDiff ℝ 1 (P i)) (n : ℕ) : ContDiff ℝ 1 (rho P n) :=
  contDiff_prod fun i _ => (factor_smooth (eps_pos n)).comp (h i)

end
end SharpPeriods.Transport
