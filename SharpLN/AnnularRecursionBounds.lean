module

public import SharpLN.AnnularRecursion
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Numerical allowances in the annular reduction

We compare the constants from §§4.1–4.4 of `papers/sharp-ln/paper.tex`
with the single primitive-recursive growth function used in §4.5.
These inequalities bound the displayed quantities. They do not establish
the analytic estimates giving rise to them.
-/

set_option autoImplicit false

namespace SharpLN.AnnularRecursion

/-- Clearance parameter of §4. -/
noncomputable def margin (B : ℕ) : ℝ := 1 / (100 * (B : ℝ))

theorem margin_pos {B : ℕ} (hB : 2 ≤ B) : 0 < margin B := by
  unfold margin
  positivity

theorem margin_small {B : ℕ} (hB : 2 ≤ B) : margin B ≤ 1 / 100 := by
  unfold margin
  have hb : (1 : ℝ) ≤ B := by exact_mod_cast (by omega : 1 ≤ B)
  gcongr
  linarith

theorem extension_room {B : ℕ} {l : ℝ} (hB : 2 ≤ B) (hl : 1 < l)
    (h : 1 / (l - 1) ≤ B) : 1 + 8 * margin B < l := by
  have hb : (0 : ℝ) < B := by exact_mod_cast (by omega : 0 < B)
  have hx := (div_le_iff₀ (by linarith : 0 < l - 1)).mp h
  have hy : 8 * margin B < l - 1 := by
    rw [margin, mul_one_div]
    apply (div_lt_iff₀ (by positivity)).mpr
    nlinarith only [hx]
  linarith

/-- Rescaling the counting radius by any factor through `1+6b`
preserves an extension with inverse gap at most `800B`. -/
theorem rescaled_extension {B : ℕ} {l R : ℝ} (hB : 2 ≤ B) (hl : 1 < l)
    (h : 1 / (l - 1) ≤ B) (hr : 0 < R) (hr' : R ≤ 1 + 6 * margin B) :
    1 + margin B / 8 < l / R ∧ 1 / (l / R - 1) ≤ 800 * B := by
  have he := extension_room hB hl h
  have hb := margin_pos hB
  have hb' := margin_small hB
  have hroom : 1 + margin B / 8 < l / R := by
    apply (lt_div_iff₀ hr).mpr
    calc
      _ ≤ (1 + margin B / 8) * (1 + 6 * margin B) :=
        mul_le_mul_of_nonneg_left hr' (by linarith)
      _ ≤ 1 + 8 * margin B := by nlinarith
      _ < _ := he
  refine ⟨hroom, ?_⟩
  calc
    _ ≤ 1 / (margin B / 8) := by gcongr; linarith
    _ = 800 * B := by
      unfold margin
      field_simp
      ring

theorem small_power_le_growth {B k : ℕ} (hB : 2 ≤ B) (hk : k ≤ 8 * B)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 10 ^ 8 * (B : ℝ)) :
    t ^ k ≤ growth B := by
  have hb : (2 : ℝ) ≤ B := by exact_mod_cast hB
  rw [growth, Nat.cast_pow, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  exact (pow_le_pow_left₀ ht ht' k).trans (pow_le_pow_right₀ (by linarith) hk)

/-- The bounds on dimension, length, inverse margin, new suprema
and differential degree fit in the format allowance. -/
theorem data_sizes {B : ℕ} (hB : 2 ≤ B) :
    4 * B + 1 ≤ growth B ∧ 800 * B ≤ growth B ∧
      B + 3 ≤ growth B ∧ 2 * B + 2 ≤ growth B := by
  have hu : 10 ^ 8 * B ≤ growth B := by
    unfold growth
    calc
      _ = (10 ^ 8 * B) ^ 1 := by rw [pow_one]
      _ ≤ _ := Nat.pow_le_pow_right (by positivity) (by omega)
  omega

theorem rule_norm {B : ℕ} (hB : 2 ≤ B) :
    20 ^ (B + 2) * (B + 1) ^ 2 ≤ growth B := by
  calc
    _ ≤ (10 ^ 8 * B) ^ (B + 2) * (10 ^ 8 * B) ^ 2 :=
      Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_left (by omega) _)
    _ = (10 ^ 8 * B) ^ (B + 2 + 2) := by rw [← pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by positivity) (by omega)

/-- Both packing estimates in §§4.2 and 4.4 use `β = b/10`. -/
theorem packing_allowances {n B : ℕ} (hn : n ≤ B) (hB : 2 ≤ B) :
    (20 / (margin B / 10)) ^ 2 ≤ growth B ∧
      (100 / (margin B / 10)) ^ (2 * n) ≤ growth B := by
  have hb : (0 : ℝ) < B := by exact_mod_cast (by omega : 0 < B)
  have he (c : ℝ) : c / (margin B / 10) = c * 1000 * B := by
    unfold margin
    field_simp
    ring
  rw [he 20, he 100]
  exact ⟨small_power_le_growth hB (by omega) (by positivity) (by linarith),
    small_power_le_growth hB (by omega) (by positivity) (by linarith)⟩

/-- Divide the total area allowance by the small-strip threshold.
The fifth power in the induction is sufficient, even for arbitrarily
many unit strips. -/
theorem area_ratio {n s B : ℕ} {q : ℝ} (hs : s ≤ n) (hn : n ≤ B) (hB : 2 ≤ B)
    (hq : 0 ≤ q) :
    (n + s : ℕ) * Real.pi * (1 + 6 * margin B) ^ 2 * q /
        (margin B ^ 2 / (2 ^ 14 * (1 + q) ^ 4)) ≤ growth B * (1 + q) ^ 5 := by
  have hb : (0 : ℝ) < B := by exact_mod_cast (by omega : 0 < B)
  have hns : ((n + s : ℕ) : ℝ) ≤ 2 * B := by exact_mod_cast (by omega : n + s ≤ 2 * B)
  have hrad : 1 + 6 * margin B ≤ 2 := by linarith [margin_small hB]
  have hp := margin_pos hB
  have hpi := Real.pi_le_four
  have hunit : 0 < 1 + q := by linarith
  have hu := small_power_le_growth hB (k := 3) (by omega)
    (by positivity : 0 ≤ (10 ^ 8 * B : ℝ)) le_rfl
  have hc : (2 * 4 * 2 ^ 2 * 100 ^ 2 * 2 ^ 14 : ℝ) * (B : ℝ) ^ 3 ≤ growth B := by
    apply le_trans _ hu
    rw [mul_pow]
    gcongr
    norm_num
  calc
    _ ≤ 2 * B * 4 * 2 ^ 2 * (1 + q) /
        (margin B ^ 2 / (2 ^ 14 * (1 + q) ^ 4)) := by
      gcongr
      linarith
    _ = (2 * 4 * 2 ^ 2 * 100 ^ 2 * 2 ^ 14 : ℝ) * (B : ℝ) ^ 3 * (1 + q) ^ 5 := by
      unfold margin
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hc (by positivity)

end SharpLN.AnnularRecursion
