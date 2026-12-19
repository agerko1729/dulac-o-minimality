module

public import PeriodElimination.Count
public import PeriodElimination.Cost

@[expose] public section

/-!
# A bound independent of the length of a formula

The finite coefficient alphabet bounds the number of distinct tests.
Boolean operations, including finite quantification, do not change
the estimate on the number of simultaneous real coordinates.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Elimination

open scoped BigOperators

open SharpLN.Delineation SharpPeriods.Height Finset SharpPeriods.Boxes SharpLN.LN

variable {n N b s : ℕ}

def Small (f : SignFormula N n) (b : ℕ) : Prop :=
  ∀ p ∈ f.tests, p.totalDegree ≤ b ∧ Bound p b

theorem Small.mono {f : SignFormula N n} (hf : Small f b) (h : b ≤ s) : Small f s :=
  fun p hp => ⟨(hf p hp).1.trans h, (hf p hp).2.mono h⟩

theorem Small.tail {f : SignFormula N 1} (hf : Small f s) (hN : 1 ≤ N) (hn : N ≤ s)
    (hs : 16 ≤ s) {x y : ℝ} (hx : levelZero^[10] s ≤ x) (hy : levelZero^[10] s ≤ y) :
    (fun _ => x) ∈ f.realize ↔ (fun _ => y) ∈ f.realize := by
  let d := max s (many N s)
  have ht : s ≤ levelZero^[3] s := levelZero_iterate s (Nat.zero_le _)
  have hd : d ≤ levelZero^[3] s := max_le ht (many_le (by omega) hn le_rfl)
  have hh : threshold N d ≤ levelZero^[10] s := by
    rw [show 10 = 7 + 3 by rfl,Function.iterate_add_apply]
    exact threshold_le (hs.trans ht) (hn.trans ht) hd
  have H : Small f d := hf.mono (le_max_left ..)
  have hc := card_tests f.tests (fun p hp => (hf p hp).1) (fun p hp => (hf p hp).2)
  exact Elimination.tail hN ⟨hc.trans (le_max_right ..),fun p hp => (H p hp).1⟩
    (fun p hp => (H p hp).2) ((Nat.cast_le.mpr hh).trans hx) ((Nat.cast_le.mpr hh).trans hy)

/-- An integer on the tail works for every eventually true condition. -/
theorem Small.eventually {f : SignFormula N 1} (hf : Small f s) (hN : 1 ≤ N) (hn : N ≤ s)
    (hs : 16 ≤ s) (he : ∀ᶠ x : ℝ in Filter.atTop, (fun _ => x) ∈ f.realize) :
    (fun _ => (levelZero^[10] s : ℝ)) ∈ f.realize := by
  obtain ⟨x,hx,hh⟩ := (he.and (Filter.eventually_ge_atTop (levelZero^[10] s : ℝ))).exists
  exact (hf.tail hN hn hs hh le_rfl).mp hx

end SharpPeriods.Elimination
