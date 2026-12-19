module

public import PeriodHeight.Constraints

@[expose] public section

/-!
# A uniform seventh-power bound per elimination
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Height

open scoped BigOperators

open SharpPeriods.Connection Finset MvPolynomial Flat

variable {n t a : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {D₀ : Data n ι}

namespace Scale

theorem start (hl : 16 ≤ t) (hr : Fintype.card ι ≤ t)
    (hg : D₀.size t) (hb : Arithmetic D₀ t) : Scale (Stage.start D₀) t := by
  refine ⟨hl, hr, Stage.start_bound _ hg, hb, hb, fun i j => ?_⟩
  rw [(Stage.start D₀).rows i (mem_univ _) j]
  split <;> first | exact hb.1 | exact Bound.zero t

variable {E : Stage D₀} (h : Scale E t)

include h

private theorem compare {c k : ℕ} (hc : c ≤ 16) (hk : k ≤ 6) : c*t^k ≤ t^7 := by
  have ht := h.large
  rw [show t^7 = t*t^6 from pow_succ' t 6]
  exact Nat.mul_le_mul (hc.trans ht) (Nat.pow_le_pow_right (by omega) hk)

theorem step {M : Mat n ι} (hM : E.constraint M) {i j : ι} (hn : M i j ≠ 0) :
    Scale (E.step hM hn) (t^7) := by
  have hc := h.constraint hM
  have hf : 4*t ≤ t^7 := by simpa using h.compare (c := 4) (k := 1) (by omega) (by omega)
  have ht : t ≤ t^7 := by omega
  have hu (B : Mat n ι) (hB : Tall B t) : Tall (B * restore M i j) (t^7) := by
    apply (hB.mul (hc.restore i j) h.rank).mono
    rw [show t * (t * (6*t^4 + 6*t^4)) = 12*t^6 by ring]
    exact h.compare (by omega) (by omega)
  refine ⟨h.large.trans ht, h.rank.trans ht, Stage.enlarge (E.step_bound hM hn h.degree) hf,
    h.first.mono ht, ⟨?_, fun k => (hu _ (h.current.2 k)).trim _⟩, hu _ h.back⟩
  refine ((hc i j).mul h.current.1).mono ?_
  rw [show 6*t^4*t = 6*t^5 by ring]
  exact h.compare (by omega) (by omega)

theorem reduce (k : ℕ) (hE : E.bounded a) (hk : E.active.card ≤ k) :
    ∃ T : Stage D₀, T.final ∧ T.bounded (4^k*a) ∧ Scale T (t^(7^k)) := by
  induction k generalizing E a t with
  | zero =>
    have hf : E.final := by
      by_contra h'
      obtain ⟨C, hc, i, j, hn⟩ := E.next h'
      have := E.step_card hc hn
      omega
    exact ⟨E, hf, by simpa using hE, by simpa using h⟩
  | succ k ih =>
    by_cases hf : E.final
    · have hl := h.large
      have he : t ≤ t^(7^(k+1)) := by
        have hp : 0 < 7^(k+1) := by positivity
        simpa using Nat.pow_le_pow_right (n := t) (by omega) (show 1 ≤ 7^(k+1) by omega)
      exact ⟨E, hf, Stage.enlarge hE (Nat.le_mul_of_pos_left _ (by positivity)), h.mono he⟩
    obtain ⟨C, hc, i, j, hn⟩ := E.next hf
    have hh := E.step_card hc hn
    have he := ih (h.step hc hn) (E.step_bound hc hn hE) (by omega)
    rw [pow_succ 4, mul_assoc, pow_succ' 7, pow_mul]
    exact he

end Scale

end SharpPeriods.Height
