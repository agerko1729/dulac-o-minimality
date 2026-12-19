module

public import PeriodConnection.Fields

@[expose] public section

/-!
# The leading Euler term in moment reduction

A common radial multiplier h gives the residual h(E−d)P
on the labels. For h homogeneous of degree n, its boundary
is (n + m − q d / 2) h. This factor is nonzero above the
fixed cutoff.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Connection

open scoped BigOperators

open Finset MvPolynomial


variable {m d q : ℕ}

def lead (q d : ℕ) (p : Poly m) : Factors m q
  | .inl _ => p
  | .inr _ => -(d : ℝ) • p

theorem lead_balance (p : Poly m) (P : Rows m q) (i : Fin q) :
    balance P (lead q d p) i = p * defect m d (P i) := by
  rw [balance_eq]
  simp only [action, lead, ← Finset.mul_sum, defect, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.id_apply, radial_apply, smul_eq_C_mul, map_neg]
  ring

def weight (m d q n : ℕ) : ℝ := n + m - q*d/2

theorem weight_ne {n : ℕ} (h : cutoff m d q < n) : weight m d q n ≠ 0 := by
  have he : q*d < n := (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)).trans_lt h
  have hr : (q : ℝ)*(d : ℝ) < n := by exact_mod_cast he
  unfold weight
  have := Nat.cast_nonneg (α := ℝ) m
  have := Nat.cast_nonneg (α := ℝ) n
  linarith

theorem lead_boundary (e : Fin m →₀ ℕ) (c : ℝ) :
    boundary (lead q d (monomial e c)) = weight m d q e.degree • monomial e c := by
  let p := monomial e c
  change boundary (lead q d p) = _ • p
  simp only [boundary, lead, sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
    ← radial_apply, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  rw [show radial m p = (e.degree : ℝ) • p from radial_monomial e c, ← add_smul, ← add_smul]
  unfold weight
  congr 1
  ring

/-- Linear forms which vanish on the polynomial boundaries of
vertical fields. The real moment integral is one such form. -/
def Invariant (P : Rows m q) (μ : Poly m →ₗ[ℝ] ℝ) : Prop :=
  ∀ v : Factors m q, balance P v = 0 → μ (boundary v) = 0

theorem Invariant.equal {P : Rows m q} {μ : Poly m →ₗ[ℝ] ℝ}
    (h : Invariant P μ) {v w : Factors m q} (he : balance P v = balance P w) :
    μ (boundary v) = μ (boundary w) := by
  have hd := h (v-w) (by rw [balance_sub, he, sub_self])
  rw [boundary_sub, map_sub, sub_eq_zero] at hd
  exact hd

end SharpPeriods.Connection
