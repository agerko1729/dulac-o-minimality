module

public import PeriodFlat.Matrix

@[expose] public section

/-!
# Clearing a common denominator

Homogenize the parameter polynomial to the given cutoff,
substitute polynomial numerators for the variables, and
use the denominator in the remaining slots.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Flat

open scoped BigOperators

open SharpPeriods.Connection Finset MvPolynomial


variable {n : ℕ} {σ : Type} (h : Poly n) (b : σ → Poly n)

def piece (k : ℕ) (a : σ →₀ ℕ) : Poly n :=
  h^(k-a.degree) * ∏ i ∈ a.support, b i ^ a i

def clearDen (k : ℕ) (p : MvPolynomial σ ℝ) : Poly n :=
  ∑ a ∈ p.support, p.coeff a • piece h b k a

theorem piece_eval {x : Point n} {y : σ → ℝ} (hy : ∀ i, eval x (b i) = eval x h * y i)
    {a : σ →₀ ℕ} {k : ℕ} (ha : a.degree ≤ k) :
    eval x (piece h b k a) = eval x h ^ k * ∏ i ∈ a.support, y i ^ a i := by
  simp only [piece, map_mul, map_pow, map_prod, hy, mul_pow, prod_mul_distrib,
    prod_pow_eq_pow_sum, ← Finsupp.degree_apply, ← mul_assoc, ← pow_add, Nat.sub_add_cancel ha]

theorem clear_eval {x : Point n} {y : σ → ℝ} (hy : ∀ i, eval x (b i) = eval x h * y i)
    {p : MvPolynomial σ ℝ} {k : ℕ} (hp : p.totalDegree ≤ k) :
    eval x (clearDen h b k p) = eval x h ^ k * eval y p := by
  conv_rhs => rw [p.as_sum, map_sum, mul_sum]
  rw [clearDen, map_sum]
  refine sum_congr rfl fun a ha => ?_
  rw [smul_eq_C_mul, map_mul, eval_C, piece_eval h b hy ((le_totalDegree ha).trans hp),
    eval_monomial]
  exact mul_left_comm _ _ _

variable {d k : ℕ}

theorem pow_degree {g : Poly n} (hg : g.totalDegree ≤ d) (r : ℕ) :
    (g^r).totalDegree ≤ r*d :=
  (totalDegree_pow _ _).trans (Nat.mul_le_mul_left r hg)

theorem clear_degree (hh : h.totalDegree ≤ d) (hb : ∀ i, (b i).totalDegree ≤ d)
    {p : MvPolynomial σ ℝ} (hp : p.totalDegree ≤ k) : (clearDen h b k p).totalDegree ≤ k*d := by
  apply totalDegree_finsetSum_le
  intro a ha
  have he : a.degree ≤ k := (le_totalDegree ha).trans hp
  have ht : (∏ i ∈ a.support, b i ^ a i).totalDegree ≤ a.degree*d := by
    apply (totalDegree_finsetProd _ _).trans
    rw [Finsupp.degree_apply, sum_mul]
    exact sum_le_sum fun i _ => pow_degree (hb i) _
  calc
    _ ≤ (piece h b k a).totalDegree := totalDegree_smul_le _ _
    _ ≤ (k-a.degree)*d + a.degree*d := (totalDegree_mul _ _).trans (Nat.add_le_add (pow_degree hh _) ht)
    _ = k*d := by rw [← Nat.add_mul, Nat.sub_add_cancel he]

end SharpPeriods.Flat
