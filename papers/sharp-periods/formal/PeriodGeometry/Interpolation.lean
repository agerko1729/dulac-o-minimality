module

public import PeriodGeometry.LogPolynomial
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
# Gluing the primary logarithms

The moduli are powers of distinct linear factors. Each local
logarithm can use any chosen scalar logarithm at its eigenvalue.
-/

noncomputable section

set_option autoImplicit false

open Polynomial

namespace SharpPeriods.Exponential

def factor (a : ℂ) : Poly := X - C a

private theorem coprime {a b : ℂ} (h : a ≠ b) (k : ℕ) :
    IsCoprime (factor a ^ k) (factor b ^ k) :=
  (isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr h))).pow

theorem interpolate (S : Finset ℂ) (k : ℕ) (L : ℂ → Poly) :
    ∃ P : Poly, ∀ a ∈ S, factor a ^ k ∣ P - L a := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | insert x S hx ih =>
    obtain ⟨P,hP⟩ := ih
    let M := ∏ a ∈ S, factor a ^ k
    have hc : IsCoprime M (factor x ^ k) :=
      IsCoprime.prod_left fun a ha => coprime (show a ≠ x by intro he; subst a; exact hx ha) k
    obtain ⟨A,B,h⟩ := hc
    let Q := P + (L x - P)*A*M
    refine ⟨Q,fun a ha => ?_⟩
    rcases Finset.mem_insert.mp ha with he | ha
    · subst a
      refine ⟨(P-L x)*B, ?_⟩
      unfold Q
      linear_combination (L x-P)*h
    · have hm : factor a ^ k ∣ M := Finset.dvd_prod_of_mem _ ha
      unfold Q
      rw [add_sub_right_comm]
      exact dvd_add (hP a ha) (dvd_mul_of_dvd_right hm _)

theorem truncated_congr {Z P Q : Poly} (h : Z ∣ P-Q) (k : ℕ) :
    Z ∣ truncated k P - truncated k Q := by
  unfold truncated
  rw [← Finset.sum_sub_distrib]
  apply Finset.dvd_sum
  intro i _
  rw [← mul_sub]
  exact dvd_mul_of_dvd_right (h.trans (sub_dvd_pow_sub_pow ..)) _

private theorem local_inverse (a : ℂ) (ha : a ≠ 0) (k : ℕ) :
    ∃ A : Poly, factor a ∣ A ∧ factor a^(k+1) ∣ truncated (k+1) A - C (a⁻¹)*X := by
  apply truncated_inverse
  refine ⟨C (a⁻¹), ?_⟩
  rw [factor, sub_mul, ← C_mul, mul_inv_cancel₀ ha, C_1, mul_comm X]

/-- The scalar part at each eigenvalue and the truncated exponential
of the remainder are prescribed simultaneously. -/
theorem fit_log (S : Finset ℂ) (hn : ∀ a ∈ S, a ≠ 0) (β : ℂ → ℂ) (k : ℕ) :
    ∃ P : Poly, ∀ a ∈ S, factor a ∣ P-C (β a) ∧
      factor a^(k+1) ∣ truncated (k+1) (P-C (β a)) - C (a⁻¹)*X := by
  classical
  have he (a : ℂ) : ∃ A : Poly, a ∈ S → factor a ∣ A ∧
      factor a^(k+1) ∣ truncated (k+1) A - C (a⁻¹)*X := by
    by_cases h : a ∈ S
    · obtain ⟨A,ha⟩ := local_inverse a (hn a h) k
      exact ⟨A,fun _ => ha⟩
    · exact ⟨0,fun h' => (h h').elim⟩
  choose A hA using he
  obtain ⟨P,hP⟩ := interpolate S (k+1) (fun a => C (β a)+A a)
  refine ⟨P,fun a ha => ?_⟩
  obtain ⟨h₁,h₂⟩ := hA a ha
  have h : factor a^(k+1) ∣ P-C (β a)-A a := by simpa only [sub_sub] using hP a ha
  have h' : factor a ∣ P-C (β a)-A a := (dvd_pow_self _ (by omega)).trans h
  constructor
  · simpa only [sub_add_cancel] using dvd_add h' h₁
  · simpa only [sub_add_sub_cancel] using dvd_add (truncated_congr h (k+1)) h₂

end SharpPeriods.Exponential