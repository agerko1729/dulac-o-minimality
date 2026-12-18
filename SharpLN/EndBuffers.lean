module

public import SharpLN.LogMesh
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Buffered end charts and their frame multipliers

The center appears only as an image value. The nonlinear
multiplier has the differential rule `u' = -u²` even
when the center tends to zero.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN.Annular.EndChart

noncomputable section

open Complex Metric

variable {β l R : ℝ} {c v : ℂ}

def factor (β : ℝ) (v : ℂ) := 1 + (β : ℂ) * v

def map (c : ℂ) (β : ℝ) (v : ℂ) := c * factor β v

def multiplier (β : ℝ) (v : ℂ) := (β : ℂ) / factor β v

theorem factor_deriv (β : ℝ) (v : ℂ) : HasDerivAt (factor β) (β : ℂ) v :=
  (hasDerivAt_const_mul (β : ℂ)).const_add 1

theorem factor_bounds (hb : 0 ≤ β) (hv : ‖v‖ < 2) :
    1 - 2 * β ≤ ‖factor β v‖ ∧ ‖factor β v‖ ≤ 1 + 2 * β := by
  have hs : ‖(β : ℂ) * v‖ ≤ 2 * β := by
    rw [norm_mul, Complex.norm_of_nonneg hb, mul_comm]
    exact mul_le_mul_of_nonneg_right hv.le hb
  have hu := norm_add_le (1 : ℂ) ((β : ℂ) * v)
  have hl := norm_sub_le (factor β v) ((β : ℂ) * v)
  rw [factor, add_sub_cancel_right, norm_one] at hl
  rw [norm_one] at hu
  unfold factor
  exact ⟨by linarith, by linarith⟩

theorem data (hb : 0 ≤ β) (hb' : β ≤ 1 / 4) (hv : ‖v‖ < 2) :
    ‖multiplier β v‖ ≤ 2 * β ∧
    HasDerivAt (map c β) (multiplier β v * map c β v) v ∧
      HasDerivAt (multiplier β) (-(multiplier β v) ^ 2) v := by
  have ht : 1 / 2 ≤ ‖factor β v‖ := by linarith [(factor_bounds hb hv).1]
  have hp : 0 < ‖factor β v‖ := by linarith
  have hn := norm_pos_iff.mp hp
  constructor
  · rw [multiplier, norm_div, Complex.norm_of_nonneg hb, div_le_iff₀ hp]
    linarith [mul_le_mul_of_nonneg_left ht hb]
  constructor
  · have hd := (factor_deriv β v).const_mul c
    have he : multiplier β v * map c β v = c * β := by
      unfold multiplier map
      field_simp
    rw [he]
    exact hd
  · have hd := (hasDerivAt_const v (β : ℂ)).div (factor_deriv β v) hn
    have he : -(multiplier β v) ^ 2 =
        (0 * factor β v - (β : ℂ) * β) / factor β v ^ 2 := by
      unfold multiplier
      ring
    rw [he]
    exact hd

theorem inside (hc : c ≠ 0) (ho : ‖c‖ ≤ 1) (hi : l ≤ ‖c‖) (hb : 0 ≤ β)
    (hR : 1 + 2 * β < R) (hl : 1 < R * (1 - 2 * β)) (hv : ‖v‖ < 2) :
    ‖map c β v‖ < R ∧ l < R * ‖map c β v‖ := by
  obtain ⟨ha, hu⟩ := factor_bounds hb hv
  rw [map, norm_mul]
  refine ⟨((mul_le_of_le_one_left (norm_nonneg _) ho).trans hu).trans_lt hR, ?_⟩
  have h := hl.trans_le (mul_le_mul_of_nonneg_left ha (by linarith))
  rw [mul_left_comm]
  exact hi.trans_lt (lt_mul_of_one_lt_right (norm_pos_iff.mpr hc) h)

theorem lift {w : ℂ} (hc : c ≠ 0) (hb : 0 < β) (hw : ‖w / c - 1‖ ≤ β) :
    let v := (w / c - 1) / (β : ℂ)
    ‖v‖ ≤ 1 ∧ map c β v = w := by
  have h : (β : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  constructor
  · rw [norm_div, Complex.norm_of_nonneg hb.le, div_le_one hb]
    exact hw
  · unfold map factor; field_simp; ring

end

end SharpLN.Annular.EndChart
