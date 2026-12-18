import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith

/-!
# An explicit growth threshold for real tetration

The recurrence alone forces positive values after time \(-1\), and
values greater than one after time zero. A fixed linear gain on that
tail suffices to beat any prescribed finite exponential iterate.
-/

noncomputable section
open Function

namespace Short

lemma exp_gain {x : ℝ} (hx : 1 ≤ x) : x + 5/4 ≤ Real.exp x := by
  have hb := Real.add_one_le_exp (x/2)
  have he : Real.exp x = Real.exp (x/2) ^ 2 := by
    rw [pow_two, ← Real.exp_add, add_halves]
  rw [he]
  nlinarith

variable {T : ℝ → ℝ} (he : ∀ t, -2 < t → T (t+1) = Real.exp (T t))
include he

theorem tetration_gt_one {t : ℝ} (ht : 0 < t) : 1 < T t := by
  have hp : 0 < T (t-1) := by
    rw [show t-1 = t-2+1 by ring, he (t-2) (by linarith)]
    exact Real.exp_pos _
  rw [← sub_add_cancel t 1, he (t-1) (by linarith), Real.one_lt_exp_iff]
  exact hp

theorem tetration_linear_lower {t : ℝ} (ht : 0 < t) :
    1 + (5/4) * (t-1) < T t := by
  have H (m : ℕ) : ∀ u : ℝ, 0 < u → u ≤ (m : ℝ) → 1 + (5/4) * (u-1) < T u := by
    induction m with
    | zero => intro u hu hu'; simp only [Nat.cast_zero] at hu'; linarith
    | succ m ih =>
      intro u hu hu'
      by_cases hb : u ≤ 1
      · linarith [tetration_gt_one he hu]
      have hpos : 0 < u-1 := by linarith
      have hg := exp_gain (tetration_gt_one he hpos).le
      rw [← he (u-1) (by linarith), sub_add_cancel] at hg
      rw [Nat.cast_succ] at hu'
      have hb' := ih (u-1) hpos (by linarith)
      linarith
  obtain ⟨m, hm⟩ := exists_nat_gt t
  exact H m t ht hm.le

theorem tetration_exceeds_add (n : ℕ) {t : ℝ} (ht : 4 * (n : ℝ) + 1 ≤ t) :
    t + n < T t := by
  have hb := tetration_linear_lower he (show 0 < t by linarith [Nat.cast_nonneg (α := ℝ) n])
  linarith

theorem tetration_iterate (n : ℕ) {s : ℝ} (hs : -2 < s) :
    T (s + n) = Real.exp^[n] (T s) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, ← add_assoc, he _ (by linarith [Nat.cast_nonneg (α := ℝ) n]),
      ih, iterate_succ_apply']

/-- The same explicit threshold works for every solution of the equation. -/
theorem tetration_growth (n : ℕ) {t : ℝ} (ht : 5 * (n : ℝ) + 1 ≤ t) :
    Real.exp^[n] t < T t := by
  have hb := tetration_exceeds_add he n (t := t-n) (by linarith)
  rw [sub_add_cancel] at hb
  have hit := tetration_iterate he n (s := t-n) (by linarith [Nat.cast_nonneg (α := ℝ) n])
  rw [sub_add_cancel] at hit
  rw [hit]
  exact (Real.exp_strictMono.iterate n) hb

theorem tetration_transexponential :
    ∀ n : ℕ, ∃ b : ℝ, ∀ t, b ≤ t → Real.exp^[n] t < T t :=
  fun n => ⟨5 * (n : ℝ) + 1, fun _ ht => tetration_growth he n ht⟩

end Short
