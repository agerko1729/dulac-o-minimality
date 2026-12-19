module

public import PeriodGKZ.Mass

@[expose] public section

/-!
# Termination and a sixth-power bound for elimination
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.GKZ

open scoped BigOperators

open SharpPeriods.Connection Finset MvPolynomial Flat Flat.Volume Volumes

namespace Scale

variable {m d l t a : ℕ} {F : Frame m d l} (h : Scale F t)

include h

private theorem compare {c k : ℕ} (hc : c ≤ 16) (hk : k ≤ 5) : c*t^k ≤ t^6 := by
  have ht := h.large
  rw [show t^6 = t*t^5 from pow_succ' t 5]
  exact Nat.mul_le_mul (hc.trans ht) (Nat.pow_le_pow_right (by omega) hk)

theorem step {M : Array m d l} (hM : F.relation M) {i j : J m d l} (hn : M i j ≠ 0) :
    Scale (F.step hM hn) (t^6) := by
  have hc := h.tall hM
  have hf : 3*t ≤ t^6 := by simpa using h.compare (c := 3) (k := 1) (by omega) (by omega)
  have ht : t ≤ t^6 := by omega
  have hl := h.large
  have hu (B : Array m d l) (hB : Height.Tall B t) : Height.Tall (B * restore M i j) (t^6) := by
    apply (hB.mul (hc.restore i j) h.card).mono
    rw [show t * (t * (6*t^3 + 6*t^3)) = 12*t^5 by ring]
    exact h.compare (by omega) (by omega)
  refine ⟨h.large.trans ht, h.count.trans ht, h.slots.trans ht,
    (F.step hM hn).small_mono (Frame.step_small hM h.degree (by omega) hn) hf,
    ⟨?_, fun k => (hu _ (h.current.2 k)).trim _⟩, hu _ h.back⟩
  refine ((hc i j).mul h.current.1).mono ?_
  rw [show 6*t^3*t = 6*t^4 by ring]
  exact h.compare (by omega) (by omega)

theorem reduce (k : ℕ) (hF : F.small a) (ha : 1 ≤ a) (hk : F.active.card ≤ k) :
    ∃ T : Frame m d l, Laws T.system T.active ∧ T.small (3^k*a) ∧ Scale T (t^(6^k)) := by
  induction k generalizing F a t with
  | zero =>
    have hf : Laws F.system F.active := by
      by_contra h'
      obtain ⟨C, hc, i, j, hn⟩ := F.next h'
      have := F.step_card hc hn
      omega
    exact ⟨F, hf, by simpa using hF, by simpa using h⟩
  | succ k ih =>
    by_cases hf : Laws F.system F.active
    · have hl := h.large
      have he : t ≤ t^(6^(k+1)) := by
        have hp : 0 < 6^(k+1) := by positivity
        simpa using Nat.pow_le_pow_right (n := t) (by omega) (show 1 ≤ 6^(k+1) by omega)
      exact ⟨F, hf, F.small_mono hF (Nat.le_mul_of_pos_left _ (by positivity)), h.mono he⟩
    obtain ⟨C, hc, i, j, hn⟩ := F.next hf
    have hh := F.step_card hc hn
    have he := ih (h.step hc hn) (Frame.step_small hc hF ha hn) (by omega) (by omega)
    rw [pow_succ 3, mul_assoc, pow_succ' 6, pow_mul]
    exact he

end Scale

end SharpPeriods.GKZ
