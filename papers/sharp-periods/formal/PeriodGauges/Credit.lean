module

public import PeriodGauges.WindowBound
public import PeriodHeight.Count

@[expose] public section

/-!
# A fixed-height majorant for the gauge construction

The minor estimate is linear in the number of unknowns.
One elimination step therefore increases the common size
bound only by a polynomial. Iterating a polynomial
requires two exponentiations even when the iteration
count is one of the input parameters.
-/

noncomputable section

set_option autoImplicit false

open SharpPeriods.Height

namespace SharpPeriods.Hermann

variable {s j k t : ℕ}

private theorem start (h : k ≤ s) : Within s 0 k := h

attribute [local irreducible] Within

theorem iterate_le {f : ℕ → ℕ} (hf : ∀ k, f k + 2 ≤ (k+2)^4) (t k : ℕ) :
    (f^[t]) k + 2 ≤ (k+2)^(4^t) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply',pow_succ,pow_mul]
    exact (hf _).trans (Nat.pow_le_pow_left ih _)

theorem iterate_within {f : ℕ → ℕ} (hf : ∀ k, f k + 2 ≤ (k+2)^4) (hs : 4 ≤ s)
    (ht : Within s j t) (hk : Within s j k) : Within s (j+2) ((f^[t]) k) := by
  have h₁ := hk.add (start (show 2 ≤ s by omega))
  have h₂ := (start hs).pow ht
  exact ((h₁.pow h₂).up (by omega)).down ((Nat.le_add_right ..).trans (iterate_le hf t k))

theorem step_le (k : ℕ) : step k + 2 ≤ (k+2)^4 := by
  unfold step
  ring_nf
  omega

theorem op_le (k : ℕ) : opRate k + 2 ≤ (k+2)^4 := by
  unfold opRate
  ring_nf
  omega

theorem rate_within (hs : 4 ≤ s) (ht : Within s j t) (hk : Within s j k) :
    Within s (j+4) (rate t k) := by
  have h₁ := (start (show 2 ≤ s by omega)).pow ht
  have h₂ : Within s (j+1) (t+1) := (ht.add (start (show 1 ≤ s by omega))).up (by omega)
  have h₃ := iterate_within step_le hs h₂ (hk.up (Nat.le_succ j))
  exact (h₁.mul h₃).up (by omega)

theorem local_within (hs : 4 ≤ s) (h : Within s j k) : Within s (j+6) (localRate k) := by
  have h₁ : Within s (j+2) (k+k*k) := (h.add (h.mul h)).up (by omega)
  exact rate_within hs (h.up (by omega)) h₁

theorem dual_within (hs : 4 ≤ s) (h : Within s j k) : Within s (j+7) (dualRate k) := by
  have h₁ : Within s (j+1) (2*k) := ((start (show 2 ≤ s by omega)).mul h).up (by omega)
  exact local_within hs h₁

theorem frame_within (hs : 4 ≤ s) (h : Within s j k) : Within s (j+16) (frameRate k) :=
  dual_within hs (dual_within hs (iterate_within op_le hs h h))

theorem op_within (hs : 4 ≤ s) (h : Within s j k) : Within s (j+2) (opRate k) :=
  iterate_within op_le hs ((start (show 1 ≤ s by omega)).up (Nat.zero_le j)) h

theorem gauge_within (hs : 4 ≤ s) (h : Within s j k) : Within s (j+24) (gaugeRate k) :=
  local_within hs (op_within hs (frame_within hs h))

theorem action_within (hs : 4 ≤ s) (h : Within s j k) : Within s (j+6) (actionRate k) := by
  have h₁ := start (show 1 ≤ s by omega)
  have h₂ := start (show 2 ≤ s by omega)
  have h₃ := start (show 3 ≤ s by omega)
  have h₄ := start hs
  have hh := h.mul h
  exact ((((h₄.mul hh).add (h₃.mul h)).add ((h.add h₁).mul hh)).add ((h.add h₂).mul (h.add hh))).up (by omega)

theorem model_within (hs : 4 ≤ s) (h : Within s j k) : Within s (j+30) (modelRate k) :=
  gauge_within hs (action_within hs h)

theorem model_bound (hs : 4 ≤ s) (hk : k ≤ s) : Within s 30 (modelRate k) :=
  model_within hs (start hk)

end SharpPeriods.Hermann