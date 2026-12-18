module

public import SharpLN.DeepProducts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Buffering deep product coordinates

Leave one unit of log width at each end of the deep region.
An edge with insufficient width needs only the end charts.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN.Annular.Deep

noncomputable section

open DeepLog Walls

variable {D h x : ℝ} {e : Edge}

def long (e : Edge) (D : ℝ) : Prop :=
  match e with
  | .ray => True
  | .segment L _ => 2 * (D + 1) < L

def shrink (e : Edge) (D : ℝ) (hl : long e D) : Edge :=
  match e with
  | .ray => .ray
  | .segment L _ => .segment (L - 2 * (D + 1)) (sub_pos.mpr hl)

theorem long_of_depth (hx : D + 2 ≤ DeepLog.depth e x) : long e D := by
  cases e with
  | ray => exact trivial
  | segment L h =>
    change 2 * (D + 1) < L
    have h := le_min_iff.mp hx
    linarith [h.1, h.2]

theorem shrink_mem (hl : long e D) (hx : D + 2 ≤ DeepLog.depth e x) :
    x - (D + 1) ∈ (shrink e D hl).range := by
  cases e with
  | ray => change 0 ≤ x - (D + 1); change D + 2 ≤ x at hx; linarith
  | segment L h =>
    change 0 ≤ x - (D + 1) ∧ x - (D + 1) ≤ L - 2 * (D + 1)
    have h := le_min_iff.mp hx
    constructor <;> linarith [h.1, h.2]

theorem shrink_buffer (hl : long e D) (hh : h ≤ 1) (hx : x ∈ (shrink e D hl).openRange h) :
    D < DeepLog.depth e (x + (D + 1)) := by
  cases e with
  | ray => change -h < x at hx; change D < x + (D + 1); linarith
  | segment L hL =>
    change -h < x ∧ x < L - 2 * (D + 1) + h at hx
    change D < min _ _
    exact lt_min (by linarith) (by linarith)

def factor (D : ℝ) : ℂ := Real.exp (-(D + 1))

theorem factor_ne (D : ℝ) : factor D ≠ 0 := by simp [factor]

theorem factor_depth {v : ℂ} (hv : v ≠ 0) :
    -Real.log ‖factor D * v‖ = -Real.log ‖v‖ + (D + 1) := by
  rw [norm_mul, factor, Complex.norm_of_nonneg (Real.exp_pos _).le,
    Real.log_mul (Real.exp_ne_zero _) (norm_ne_zero_iff.mpr hv), Real.log_exp]
  ring

/-- The scaled counting annulus covers the entire deep part,
preserving phases and positivity. -/
theorem factor_lift (hl : long e D) {w : ℂ} (hw : w ≠ 0) (hx : D + 2 ≤ DeepLog.depth e (-Real.log ‖w‖)) :
    let v := w / factor D
    v ≠ 0 ∧ ‖v‖ ≤ 1 ∧ (shrink e D hl).inner ≤ ‖v‖ ∧ factor D * v = w := by
  let v := w / factor D
  have hv : v ≠ 0 := div_ne_zero hw (factor_ne _)
  have he : factor D * v = w := mul_div_cancel₀ _ (factor_ne _)
  have hy := factor_depth (D := D) hv
  rw [he] at hy
  have hm := shrink_mem hl hx
  rw [hy, add_sub_cancel_right] at hm
  obtain ⟨h₁, h₂⟩ := ((shrink e D hl).log_closed hv).mp hm
  exact ⟨hv, h₁, h₂, he⟩

theorem factor_buffer (hl : long e D) (hh : h ≤ 1) {v : ℂ} (hv : v ≠ 0)
    (hu : ‖v‖ < Real.exp h) (hb : (shrink e D hl).inner < Real.exp h * ‖v‖) :
    D < DeepLog.depth e (-Real.log ‖factor D * v‖) := by
  rw [factor_depth hv]
  exact shrink_buffer hl hh (((shrink e D hl).log_open hv h).mpr ⟨hu, hb⟩)

end

end SharpLN.Annular.Deep
