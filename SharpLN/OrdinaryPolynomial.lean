module

public import SharpLN.PolynomialNorm
public import Mathlib.Analysis.Complex.OperatorNorm

@[expose] public section

/-!
# Coefficient norms of the realified rules

Expand each variable as a real part plus i times the imaginary
part. Taking either component of the coefficients of the
resulting polynomial can only decrease their sum of norms.
-/

namespace SharpLN.Ordinary

open MvPolynomial SharpLN.Polynomial

noncomputable section

set_option autoImplicit false

variable {σ τ : Type*}

def realNorm (p : MvPolynomial σ ℝ) := ∑ d ∈ p.support, |p.coeff d|

def coeffs (L : ℂ →L[ℝ] ℝ) (p : MvPolynomial σ ℂ) : MvPolynomial σ ℝ :=
  ∑ d ∈ p.support, monomial d (L (p.coeff d))

theorem coeffs_apply (L : ℂ →L[ℝ] ℝ) (p : MvPolynomial σ ℂ) (d : σ →₀ ℕ) :
    (coeffs L p).coeff d = L (p.coeff d) := by
  classical
  by_cases h : d ∈ p.support
  · simp [coeffs, coeff_monomial, h]
  · simp [coeffs, coeff_monomial, h, notMem_support_iff.mp h]

theorem coeffs_support (L : ℂ →L[ℝ] ℝ) (p : MvPolynomial σ ℂ) :
    (coeffs L p).support ⊆ p.support := by
  intro d hd
  by_contra h
  exact mem_support_iff.mp hd (by rw [coeffs_apply, notMem_support_iff.mp h, map_zero])

theorem coeffs_degree (L : ℂ →L[ℝ] ℝ) (p : MvPolynomial σ ℂ) :
    (coeffs L p).totalDegree ≤ p.totalDegree :=
  Finset.sup_le fun _ hd => le_totalDegree (coeffs_support L p hd)

theorem coeffs_norm (L : ℂ →L[ℝ] ℝ) (hL : ∀ z, |L z| ≤ ‖z‖) (p : MvPolynomial σ ℂ) :
    realNorm (coeffs L p) ≤ norm₁ p := by
  unfold realNorm norm₁
  simp only [coeffs_apply]
  exact (Finset.sum_le_sum fun d _ => hL (p.coeff d)).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (coeffs_support L p) (fun _ _ _ => norm_nonneg _))

theorem coeffs_eval (L : ℂ →L[ℝ] ℝ) (p : MvPolynomial σ ℂ) (x : σ → ℝ) :
    eval x (coeffs L p) = L (eval (fun j => (x j : ℂ)) p) := by
  rw [coeffs, map_sum, eval_eq, map_sum]
  apply Finset.sum_congr rfl
  intro d _
  rw [eval_monomial]
  simp only [Finsupp.prod, ← Complex.ofReal_pow, ← Complex.ofReal_prod]
  rw [mul_comm (p.coeff _), ← Complex.real_smul, map_smul, smul_eq_mul, mul_comm]

def column (j : σ → Bool → τ) (k : σ) : MvPolynomial τ ℂ :=
  X (j k false) + C Complex.I * X (j k true)

def split (j : σ → Bool → τ) (L : ℂ →L[ℝ] ℝ) (p : MvPolynomial σ ℂ) : MvPolynomial τ ℝ :=
  coeffs L (p.eval₂ C (column j))

theorem split_degree (j : σ → Bool → τ) (L : ℂ →L[ℝ] ℝ) (p : MvPolynomial σ ℂ) :
    (split j L p).totalDegree ≤ p.totalDegree := by
  have hc (k : σ) : (column j k).totalDegree ≤ 1 :=
    (totalDegree_add _ _).trans (max_le (by simp) ((totalDegree_mul _ _).trans (by simp)))
  exact (coeffs_degree _ _).trans ((degree_subst p _ hc).trans_eq (mul_one _))

theorem split_norm (j : σ → Bool → τ) (L : ℂ →L[ℝ] ℝ) (hL : ∀ z, |L z| ≤ ‖z‖)
    (p : MvPolynomial σ ℂ) : realNorm (split j L p) ≤ norm₁ p * 2 ^ p.totalDegree := by
  refine (coeffs_norm L hL _).trans (norm₁_subst_le _ _ (by norm_num) fun k => ?_)
  have h := norm₁_mul_le (C Complex.I) (X (j k true))
  refine (norm₁_add_le _ _).trans ?_
  simp only [norm₁_X, norm₁_C, Complex.norm_I] at h ⊢
  linarith

theorem split_eval (j : σ → Bool → τ) (L : ℂ →L[ℝ] ℝ) (p : MvPolynomial σ ℂ) (x : τ → ℝ) :
    eval x (split j L p) = L (eval (fun k => ⟨x (j k false), x (j k true)⟩) p) := by
  let y := fun t => (x t : ℂ)
  have hc (k : σ) : eval y (column j k) = ⟨x (j k false), x (j k true)⟩ := by
    simp [column, Complex.mk_eq_add_mul_I, y, mul_comm]
  have he : (eval y).comp C = RingHom.id ℂ := by ext a; simp
  rw [split, coeffs_eval]
  change L (eval y (eval₂ C (column j) p)) = _
  rw [eval_eval₂, he, funext hc, eval₂_id]
end
end SharpLN.Ordinary
