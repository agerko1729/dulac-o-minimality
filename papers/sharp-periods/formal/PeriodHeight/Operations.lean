module

public import PeriodHeight.Bound

@[expose] public section

/-!
# Arithmetic estimates for sums, products and derivatives

A single bound on the sum of absolute coefficients controls
the size of every integer coefficient.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Height

open scoped BigOperators

open SharpPeriods.Connection Finset MvPolynomial SharpLN.Polynomial

namespace Bound

variable {n a d : ℕ} {p : Poly n} {ι : Type*} {g : ι → Poly n} (s : Finset ι)

theorem sum (h : ∀ i ∈ s, Bound (g i) a) :
    Bound (∑ i ∈ s, g i) (s.card*a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero (n := n) 0
  | @insert i s hi ih =>
    simpa only [sum_insert hi, card_insert_of_notMem hi, Nat.succ_mul, add_comm] using
      (h i (mem_insert_self ..)).add (ih (fun j hj => h j (mem_insert_of_mem hj)))

theorem prod (h : ∀ i ∈ s, Bound (g i) a) :
    Bound (∏ i ∈ s, g i) (a^s.card) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one (n := n)
  | @insert i s hi ih =>
    simpa only [prod_insert hi, card_insert_of_notMem hi, pow_succ'] using
      (h i (mem_insert_self ..)).mul (ih (fun j hj => h j (mem_insert_of_mem hj)))

theorem derivative (h : Bound p a) (hd : p.totalDegree ≤ d) (i : Fin n) :
    Bound (pderiv i p) (d*a) := by
  constructor
  · obtain ⟨q, hq⟩ := h.int
    exact ⟨pderiv i q, by rw [← pderiv_map, hq]⟩
  · have hp : mass (pderiv i p) ≤ (d : ℝ) * mass p := by
      conv_lhs => rw [mass, as_sum p, map_sum, map_sum]
      refine (norm₁_sum_le ..).trans ?_
      rw [mass_eq, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro b hb
      rw [pderiv_monomial, map_monomial, norm₁_monomial]
      change ‖(↑(p.coeff b * (b i : ℝ)) : ℂ)‖ ≤ _
      simp only [Complex.norm_real, Real.norm_eq_abs, abs_mul, Nat.abs_cast]
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr ((le_degreeOf_of_mem_support i hb).trans ((degreeOf_le_totalDegree ..).trans hd)))
        (abs_nonneg _)
    rw [Nat.cast_mul]
    exact hp.trans (mul_le_mul_of_nonneg_left h.le (Nat.cast_nonneg _))

end Bound

end SharpPeriods.Height
