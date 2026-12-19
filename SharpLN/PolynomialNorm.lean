module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

/-!
# Coefficient budget under polynomial substitution

An LN differential equation is charged for the sum of the absolute
values of its coefficients. For the polynomial tests only the degree
needs to be controlled. The two substitution estimates are separate.
-/

set_option autoImplicit false

namespace SharpLN.Polynomial

open MvPolynomial

noncomputable section

variable {σ τ : Type*}

/-- The coefficient one-norm used in the original format. -/
def norm₁ (p : MvPolynomial σ ℂ) : ℝ := ∑ d ∈ p.support, ‖p.coeff d‖

theorem norm₁_nonneg (p : MvPolynomial σ ℂ) : 0 ≤ norm₁ p :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

private theorem norm₁_eq (p : MvPolynomial σ ℂ) {s : Finset (σ →₀ ℕ)} (h : p.support ⊆ s) :
    norm₁ p = ∑ d ∈ s, ‖p.coeff d‖ := by
  classical
  unfold norm₁
  exact Finset.sum_subset h fun d _ hd => by
    have : p.coeff d = 0 := by simpa only [mem_support_iff, not_not] using hd
    simp only [this, norm_zero]

@[simp] theorem norm₁_zero : norm₁ (0 : MvPolynomial σ ℂ) = 0 := by simp [norm₁]

@[simp] theorem norm₁_monomial (d : σ →₀ ℕ) (c : ℂ) :
    norm₁ (monomial d c) = ‖c‖ := by
  classical
  rw [norm₁_eq _ support_monomial_subset]
  simp

@[simp] theorem norm₁_C (c : ℂ) : norm₁ (C c : MvPolynomial σ ℂ) = ‖c‖ :=
  norm₁_monomial _ _

@[simp] theorem norm₁_one : norm₁ (1 : MvPolynomial σ ℂ) = 1 := by
  simpa using (norm₁_C (σ := σ) 1)

@[simp] theorem norm₁_X (j : σ) : norm₁ (X j : MvPolynomial σ ℂ) = 1 := by
  exact (norm₁_monomial _ _).trans norm_one

theorem norm₁_add_le (p q : MvPolynomial σ ℂ) : norm₁ (p + q) ≤ norm₁ p + norm₁ q := by
  classical
  rw [norm₁_eq (p+q) support_add,
    norm₁_eq (s := p.support ∪ q.support) p Finset.subset_union_left,
    norm₁_eq (s := p.support ∪ q.support) q Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => norm_add_le _ _

theorem norm₁_sum_le {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ ℂ) :
    norm₁ (∑ i ∈ s, f i) ≤ ∑ i ∈ s, norm₁ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (norm₁_add_le _ _).trans (add_le_add le_rfl ih)

theorem norm₁_mul_le (p q : MvPolynomial σ ℂ) :
    norm₁ (p * q) ≤ norm₁ p * norm₁ q := by
  classical
  have hm (d : σ →₀ ℕ) (c : ℂ) : norm₁ (monomial d c * q) ≤ ‖c‖ * norm₁ q := by
    conv_lhs => rw [as_sum q, Finset.mul_sum]
    refine (norm₁_sum_le _ _).trans_eq ?_
    rw [norm₁, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [monomial_mul_monomial, norm₁_monomial, norm_mul]
  conv_lhs => rw [as_sum p, Finset.sum_mul]
  refine (norm₁_sum_le _ _).trans ?_
  rw [norm₁, Finset.sum_mul]
  exact Finset.sum_le_sum fun _ _ => hm _ _

theorem norm₁_pow_le (p : MvPolynomial σ ℂ) (k : ℕ) :
    norm₁ (p ^ k) ≤ norm₁ p ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (norm₁_mul_le _ _).trans (mul_le_mul_of_nonneg_right ih (norm₁_nonneg _))

theorem norm₁_prod_le {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ ℂ) :
    norm₁ (∏ i ∈ s, f i) ≤ ∏ i ∈ s, norm₁ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (norm₁_mul_le _ _).trans (mul_le_mul_of_nonneg_left ih (norm₁_nonneg _))

/-- No norm hypothesis on the coefficients of the outer test. -/
theorem degree_subst (p : MvPolynomial σ ℂ) (f : σ → MvPolynomial τ ℂ)
    {k : ℕ} (hf : ∀ i, (f i).totalDegree ≤ k) :
    (p.eval₂ C f).totalDegree ≤ p.totalDegree * k := by
  classical
  rw [eval₂_eq]
  apply totalDegree_finsetSum_le
  intro d hd
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  calc
    _ ≤ ∑ i ∈ d.support, (f i ^ d i).totalDegree := totalDegree_finsetProd _ _
    _ ≤ ∑ i ∈ d.support, d i * k := Finset.sum_le_sum fun i _ =>
      (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hf i))
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      exact Nat.mul_le_mul_right k (le_totalDegree hd)

/-- The factor introduced into a rule norm depends only on the old
degree and the one-norms of the coordinate substitutions. -/
theorem norm₁_subst_le (p : MvPolynomial σ ℂ) (f : σ → MvPolynomial τ ℂ)
    {L : ℝ} (hL : 1 ≤ L) (hf : ∀ i, norm₁ (f i) ≤ L) :
    norm₁ (p.eval₂ C f) ≤ norm₁ p * L ^ p.totalDegree := by
  classical
  rw [eval₂_eq]
  refine (norm₁_sum_le _ _).trans ?_
  rw [norm₁, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro d hd
  refine (norm₁_mul_le _ _).trans ?_
  rw [norm₁_C]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  calc
    _ ≤ ∏ i ∈ d.support, norm₁ (f i ^ d i) := norm₁_prod_le _ _
    _ ≤ ∏ i ∈ d.support, L ^ d i := Finset.prod_le_prod₀ (fun i _ => norm₁_nonneg _)
      (fun i _ => (norm₁_pow_le _ _).trans (pow_le_pow_left₀ (norm₁_nonneg _) (hf i) _))
    _ ≤ _ := by
      rw [Finset.prod_pow_eq_pow_sum]
      exact pow_le_pow_right₀ hL (le_totalDegree hd)

end

end SharpLN.Polynomial
