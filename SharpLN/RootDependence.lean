module

public import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.Polynomial.FieldDivision

/-!
# Detecting distinct roots with a dependence test

For a nonzero polynomial, the smallest degree of a nonzero
multiplier taking its derivative into the principal ideal of
the polynomial is the number of distinct complex roots.
Constants are allowed.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN.Delineation

open Polynomial

noncomputable section

theorem dvd_criterion {p q : Polynomial ℂ} (hp : p ≠ 0) :
    p ∣ q * p.derivative ↔ ∀ z, p.IsRoot z → q.IsRoot z := by
  by_cases hq : q = 0
  · simp [hq]
  by_cases hd : p.derivative = 0
  · have hn := derivative_eq_zero.mp hd
    have he : p.roots = 0 := Multiset.card_eq_zero.mp (by
      have := card_roots' p
      omega)
    constructor
    · intro _ z hz
      have := (mem_roots hp).mpr hz
      simp [he] at this
    · simp [hd]
  have hprod := mul_ne_zero hq hd
  rw [(IsAlgClosed.splits p).dvd_iff_roots_le_roots hp hprod, roots_mul hprod,
    Multiset.le_iff_count]
  simp only [Multiset.count_add, count_roots]
  constructor
  · intro h z hz
    have hle := h z
    rw [derivative_rootMultiplicity_of_root hz] at hle
    have hpos := (rootMultiplicity_pos hp).mpr hz
    exact (rootMultiplicity_pos hq).mp (by omega)
  · intro h z
    by_cases hz : p.IsRoot z
    · rw [derivative_rootMultiplicity_of_root hz]
      have hpos := (rootMultiplicity_pos hq).mpr (h z hz)
      omega
    · simp [rootMultiplicity_eq_zero hz]

theorem distinct_le_degree (p : Polynomial ℂ) : p.roots.toFinset.card ≤ p.natDegree :=
  (Multiset.toFinset_card_le _).trans (card_roots' p)

/-- No polynomial gcd or square-free factor needs to be chosen continuously. -/
theorem root_count_lt {p : Polynomial ℂ} (hp : p ≠ 0) (k : ℕ) :
    p.roots.toFinset.card < k ↔
      ∃ q : Polynomial ℂ, q ≠ 0 ∧ q.natDegree < k ∧ p ∣ q * p.derivative := by
  constructor
  · intro hk
    let q := ∏ z ∈ p.roots.toFinset, (X - C z)
    refine ⟨q, Finset.prod_ne_zero_iff.mpr (fun z _ => X_sub_C_ne_zero z), ?_, ?_⟩
    · simpa [q] using hk
    · apply (dvd_criterion hp).mpr
      intro z hz
      unfold IsRoot q
      rw [eval_prod]
      exact Finset.prod_eq_zero (Multiset.mem_toFinset.mpr ((mem_roots hp).mpr hz)) (by simp)
  · rintro ⟨q, hq, hd, hv⟩
    have hsub : p.roots.toFinset ⊆ q.roots.toFinset := by
      intro z hz
      rw [Multiset.mem_toFinset, mem_roots hp] at hz
      rw [Multiset.mem_toFinset, mem_roots hq]
      exact (dvd_criterion hp).mp hv z hz
    exact (Finset.card_le_card hsub).trans_lt ((distinct_le_degree q).trans_lt hd)

end
end SharpLN.Delineation
