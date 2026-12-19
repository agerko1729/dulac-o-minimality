module

public import PeriodConnection.Coefficients
public import Mathlib.Algebra.MvPolynomial.PDeriv

@[expose] public section

/-!
# Coordinate and radial Euler derivatives

The residual of the radial Euler identity has strictly lower
degree. This is the gain used to reduce high-degree moments.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Connection

open scoped BigOperators

open Finset MvPolynomial


variable {m : ℕ}

def delta (i : Fin m) : Poly m →ₗ[ℝ] Poly m where
  toFun p := X i * pderiv i p
  map_add' p q := by rw [map_add, mul_add]
  map_smul' a p := by
    simp only [smul_eq_C_mul, pderiv_C_mul, RingHom.id_apply]
    exact mul_left_comm _ _ _

theorem delta_monomial (i : Fin m) (e : Fin m →₀ ℕ) (c : ℝ) :
    delta i (monomial e c) = (e i : ℝ) • monomial e c := by
  rw [Nat.cast_smul_eq_nsmul]
  exact X_mul_pderiv_monomial

theorem delta_degree (i : Fin m) (p : Poly m) : (delta i p).totalDegree ≤ p.totalDegree := by
  conv_lhs => rw [p.as_sum, map_sum]
  refine totalDegree_finsetSum_le (fun e he => ?_)
  rw [delta_monomial]
  exact (totalDegree_smul_le _ _).trans ((totalDegree_monomial_le _ _).trans (le_totalDegree he))

def radial (m : ℕ) : Poly m →ₗ[ℝ] Poly m := ∑ i : Fin m, delta i

theorem radial_apply (p : Poly m) : radial m p = ∑ i, delta i p := by
  simp [radial]

theorem radial_monomial (e : Fin m →₀ ℕ) (c : ℝ) :
    radial m (monomial e c) = (e.degree : ℝ) • monomial e c := by
  simp only [radial_apply, delta_monomial, ← Finset.sum_smul, Finsupp.degree_eq_sum,
    Nat.cast_sum]

def defect (m d : ℕ) : Poly m →ₗ[ℝ] Poly m := radial m - (d : ℝ) • LinearMap.id

theorem defect_degree (d : ℕ) (p : Poly m) (hp : p.totalDegree ≤ d) :
    (defect m d p).totalDegree ≤ d-1 := by
  conv_lhs => rw [p.as_sum, map_sum]
  refine totalDegree_finsetSum_le (fun e he => ?_)
  have hk : e.degree ≤ d := (le_totalDegree he).trans hp
  change (radial m (monomial e _) - (d : ℝ) • monomial e _).totalDegree ≤ _
  rw [radial_monomial, ← sub_smul]
  rcases eq_or_lt_of_le hk with h | h
  · simp [h]
  · exact (totalDegree_smul_le _ _).trans
      ((totalDegree_monomial_le _ _).trans (show e.degree ≤ _ by omega))

end SharpPeriods.Connection
