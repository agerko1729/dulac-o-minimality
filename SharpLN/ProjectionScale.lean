module

public import SharpLN.CurveProjections
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Constants for projections involving depth

Rescale the depth by a fixed fraction of the margin divided
by the transverse bound. The small mass in a buffered band
pays for shallow graphs. The fiber count on the distinguished
coordinate pays for steep graphs.
-/

namespace SharpLN.Annular

open AnnularRecursion Set

noncomputable section

set_option autoImplicit false

theorem quarter_radius (B : ℕ) (a : ℝ) :
    cutRadius B a ^ 2 ≤ 2 * cutRadius B (a+1/4) ^ 2 := by
  have hd : Real.exp (1/2) ≤ 2 := by
    have h := Real.add_one_le_exp (-(1/2))
    rw [Real.exp_neg, inv_eq_one_div, le_div_iff₀ (Real.exp_pos _)] at h
    linarith
  have he : cutRadius B a ^ 2 = Real.exp (1/2) * cutRadius B (a+1/4) ^ 2 := by
    unfold cutRadius
    rw [pow_two, pow_two, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  rw [he]
  exact mul_le_mul_of_nonneg_right hd (sq_nonneg _)

theorem log_dist {r x y : ℝ} (hr : 0 < r) (hx : r ≤ x) (hy : r ≤ y) :
    r * dist (Real.log x) (Real.log y) ≤ dist x y := by
  wlog h : y ≤ x generalizing x y
  · rw [dist_comm (Real.log x), dist_comm x]
    exact this hy hx (le_of_not_ge h)
  have h₁ := hr.trans_le hx
  have h₂ := hr.trans_le hy
  have hlog := Real.log_le_log h₂ h
  rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hlog), abs_of_nonneg (sub_nonneg.mpr h)]
  have hv := Real.log_le_sub_one_of_pos (div_pos h₁ h₂)
  rw [Real.log_div h₁.ne' h₂.ne', sub_le_iff_le_add] at hv
  have hv' : (Real.log x - Real.log y + 1) * y ≤ x :=
    (le_div_iff₀ h₂).mp (by linarith)
  nlinarith only [hv', mul_nonneg (sub_nonneg.mpr hy) (sub_nonneg.mpr hlog)]

def depthScale (B : ℕ) (q : ℝ) := margin B / (512 * q)

theorem scale_bounds {B : ℕ} {q : ℝ} (hB : 2 ≤ B) (hq : 1 ≤ q) :
    0 < depthScale B q ∧ depthScale B q ≤ margin B ∧ margin B ≤ 1 ∧
      8 * threshold B q ≤ depthScale B q * margin B / 64 := by
  have hb := margin_pos hB
  have hq' := zero_lt_one.trans_le hq
  have hB' : (2 : ℝ) ≤ B := by exact_mod_cast hB
  have hp : 16 * q ≤ (1+q)^4 := by
    have h : 4*q ≤ (1+q)^2 := by nlinarith [sq_nonneg (1-q)]
    have h' : 4 ≤ (1+q)^2 := by linarith
    nlinarith only [mul_le_mul h h' (by norm_num : (0 : ℝ) ≤ 4) (sq_nonneg (1+q))]
  unfold depthScale
  refine ⟨by positivity, div_le_self hb.le (by linarith), ?_, ?_⟩
  · unfold margin
    exact div_le_self (by norm_num) (by linarith)
  unfold threshold
  field_simp
  nlinarith only [hp]

theorem depth_projection_bound {B : ℕ} {q : ℝ} (hB : 2 ≤ B) (hq : 1 ≤ q) (a : ℝ)
    {A D : ℝ} (hA : A ≤ 8 * threshold B q)
    (h : depthScale B q * D ≤ 2 * (11/10)^2 * A +
      2 * (11/10 * (depthScale B q / cutRadius B (a+1/4)))^2 * (Real.pi * cutRadius B a ^ 2 * q)) :
    D ≤ margin B / 12 := by
  let t := depthScale B q
  let b := margin B
  let r := cutRadius B (a+1/4)
  let R := cutRadius B a
  obtain ⟨ht, _, _, ha⟩ := scale_bounds hB hq
  have hr : 0 < r := Real.exp_pos _
  have hq' := zero_lt_one.trans_le hq
  have he : 8 * q * t^2 = t * b / 64 := by
    unfold t depthScale b
    field_simp
    ring
  have hR : Real.pi * R^2 ≤ 8 * r^2 := by
    have h' : Real.pi ≤ 4 := by linarith [Real.pi_div_two_le_two]
    nlinarith only [mul_le_mul h' (quarter_radius B a) (sq_nonneg R) (by norm_num : (0:ℝ) ≤ 4)]
  have h₁ : 2 * (11/10 * (t/r))^2 * (Real.pi * R^2 * q) ≤ 2 * (11/10)^2 * (t*b/64) := by
    calc
      _ ≤ 2 * (11/10 * (t/r))^2 * (8 * r^2 * q) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hR hq'.le) (by positivity)
      _ = _ := by rw [← he]; field_simp
  change t * D ≤ _ at h
  apply (mul_le_mul_iff_right₀ ht).mp
  have hb := margin_pos hB
  dsimp only [t, b, R, r] at h₁ h
  nlinarith only [h, h₁, hA.trans ha, mul_pos ht hb]

end

end SharpLN.Annular
