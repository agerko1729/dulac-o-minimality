module

public import PeriodConnection.Slots

@[expose] public section

/-!
# Extending a bounded monomial basis

Every higher monomial is a low one times a polynomial of
degree at most the change in cutoff.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Connection

open scoped BigOperators

open Finset MvPolynomial


variable {m k q : ℕ}

theorem split_power (b : ℕ) (e : Fin m →₀ ℕ) (he : e.degree ≤ k+b) :
    ∃ (a : Power m k) (r : Poly m), r.totalDegree ≤ b ∧
      monomial e 1 = r * monomial a.1 1 := by
  induction b generalizing e with
  | zero => exact ⟨⟨e, he⟩, 1, by simp, by simp⟩
  | succ b ih =>
    by_cases hb : e.degree ≤ k+b
    · obtain ⟨a, r, hr, he⟩ := ih _ hb
      exact ⟨a, r, by omega, he⟩
    have hj : ∃ j, 1 ≤ e j := by
      by_contra! h
      have hz : e = 0 := by ext j; simpa using (show e j = 0 by have := h j; omega)
      simp [hz] at hb
    obtain ⟨j, hj⟩ := hj
    let f := e - Finsupp.single j 1
    have h : f + Finsupp.single j 1 = e := tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hj)
    have hk : f.degree ≤ k+b := by
      have hh := congrArg Finsupp.degree h
      simp only [map_add, Finsupp.degree_single] at hh
      omega
    obtain ⟨a, r, hr, ha⟩ := ih _ hk
    refine ⟨a, X j * r, (totalDegree_mul _ _).trans (by simp; omega), ?_⟩
    rw [mul_assoc, ← ha, mul_comm, X, monomial_mul_monomial, h, one_mul]

theorem split_units (b : ℕ) (i : Slot m (k+b) q) :
    ∃ (j : Slot m k q) (r : Poly m), r.totalDegree ≤ b ∧ units i = r • units j := by
  obtain ⟨a, r, hr, he⟩ := split_power b i.2.val i.2.prop
  refine ⟨(i.1,a), r, hr, ?_⟩
  funext l
  simp only [Pi.smul_apply, smul_eq_mul, units, Pi.single_apply, mul_ite, mul_zero, he]

end SharpPeriods.Connection
