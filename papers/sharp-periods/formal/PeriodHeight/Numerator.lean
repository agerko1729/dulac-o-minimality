module

public import PeriodHeight.Lifts
public import PeriodConnection.Integrals

@[expose] public section

/-!
# Differentiation with a lift weighted by the whole numerator

A separate lift of a direction multiplied by a monomial
gives the derivative of that moment directly. Independence
of lift is the vertical divergence identity.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Height

open scoped BigOperators

open SharpPeriods.Connection Finset MvPolynomial

variable {m d q : ℕ}

theorem delta_mul (p u : Poly m) (i : Fin m) :
    delta i (p*u) = u*delta i p + p*delta i u := by
  change X i * pderiv i (p*u) = u*(X i * pderiv i p) + p*(X i * pderiv i u)
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  ring

theorem boundary_mul (p : Poly m) (v : Factors m q) : boundary (p • v) = evolve v p := by
  have he (k : Fin m) : delta k ((p • v) (.inl k)) + (p • v) (.inl k) =
      v (.inl k) * delta k p + p * (delta k (v (.inl k)) + v (.inl k)) := by
    rw [Pi.smul_apply, smul_eq_mul, delta_mul]
    ring
  unfold evolve action boundary
  simp only [he, Finset.sum_add_distrib]
  simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, smul_eq_C_mul, Finset.sum_add_distrib]
  ring

theorem boundary_scalar (c : ℝ) (v : Factors m q) : boundary (c • v) = c • boundary v := by
  simp only [boundary, Pi.smul_apply, map_smul, ← smul_add, ← Finset.smul_sum]
  rw [smul_comm (1/2 : ℝ), smul_add]

theorem balance_mul (P : Rows m q) (p : Poly m) (v : Factors m q) :
    balance P (p • v) = p • balance P v :=
  combine_mul _ v p

theorem same_lift {P : Rows m q} {μ : Poly m →ₗ[ℝ] ℝ} (hμ : Invariant P μ)
    {v w : Factors m q} (he : balance P v = balance P w) : μ (boundary v) = μ (boundary w) := by
  have h := hμ (v-w) (by rw [balance_sub, he, sub_self])
  rw [boundary_sub, map_sub, sub_eq_zero] at h
  exact h

variable (T : Pivot m d q) {s : Coeffs m d q} (hs : s ∈ T.regular) (hb : Transport.Boundary s)

include hs hb in
theorem weighted_derivative {p : Poly m} {j : Slot m d q} {v : Factors m q} {h : ℝ}
    (he : balance (poly s) v = -(h • (p • units j))) :
    h * fderiv ℝ (fun z => Transport.pmoment z p) s (direction j) = Transport.pmoment s (boundary v) := by
  let μ := Transport.functional T.unit_fields hs hb
  let u := T.driver (units j) (T.lift s)
  have hu : balance (poly s) u = -units j := T.driver_solve s hs _ fun i =>
    (units_degree j i).trans (Nat.le_mul_of_pos_left _ (by have := j.1.isLt; omega))
  have he' : balance (poly s) (h • (p • u)) = balance (poly s) v := by
    rw [balance_scale, balance_mul, hu, he, smul_neg, smul_neg]
  rw [(T.derivative hs hb p).2]
  change h * μ (evolve u p) = μ (boundary v)
  rw [← same_lift (T.moments_invariant hs hb) he', boundary_scalar, boundary_mul, map_smul, smul_eq_mul]

end SharpPeriods.Height
