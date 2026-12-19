module

public import ScalarRule
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Real.Pi.Bounds

/-! # Bounds on the doubled complex disc, independent of the frequency -/

@[expose] public section
noncomputable section
namespace Pfaffian.Fixed
open Complex

def t (n : ℕ) := Real.pi * (a n + 1)
def c (n : ℕ) := (2 * (n : ℝ)^2)⁻¹
def v (n : ℕ) (z : ℂ) := ((a n : ℂ) - z)⁻¹
def arg (n : ℕ) (z : ℂ) := t n * v n z - Real.pi
def S (n : ℕ) (z : ℂ) := Complex.sin (arg n z)
def C (n : ℕ) (z : ℂ) := Complex.cos (arg n z)
def R (n : ℕ) (z : ℂ) := 1 + c n * (v n z)^2 * C n z
def Q (n : ℕ) (z : ℂ) := (R n z)⁻¹

variable {n : ℕ} {z : ℂ}

theorem coefficients (hn : 2 ≤ n) : 0 < t n ∧ t n ≤ 8 ∧ 0 < c n ∧ c n ≤ 1/8 := by
  have ht : 2 ≤ (n : ℝ) := by exact_mod_cast hn
  have ha : 1 < a n := a_gt hn
  have ha' : a n ≤ 3/2 := by
    unfold a
    linarith [one_div_le_one_div_of_le (show (0:ℝ) < 2 by norm_num) ht, one_div (n:ℝ)]
  unfold t c
  refine ⟨by positivity,by nlinarith [Real.pi_pos,Real.pi_lt_d2],by positivity,?_⟩
  rw [← one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)

private theorem trig_bounds {w : ℂ} (hw : |w.im| ≤ 1) :
    ‖Complex.sin w‖ < 2 ∧ ‖Complex.cos w‖ < 2 := by
  let p := exp (w * I)
  let q := exp (-w * I)
  have h : ‖p‖ + ‖q‖ < 4 := by
    simp only [p,q,norm_exp,mul_re,I_re,I_im,neg_im,mul_zero,mul_one,zero_sub,neg_neg]
    have ha := abs_le.mp hw
    have small (x : ℝ) (hx : x ≤ 1) := (Real.exp_le_exp.mpr hx).trans_lt Real.exp_one_lt_three
    rcases le_total w.im 0 with k | k
    · linarith [small _ (show -w.im ≤ 1 by linarith),Real.exp_le_one_iff.mpr k]
    linarith [small _ ha.2,Real.exp_le_one_iff.mpr (neg_nonpos.mpr k)]
  change ‖(q - p) * I / 2‖ < 2 ∧ ‖(p + q) / 2‖ < 2
  rw [norm_div,norm_mul,norm_I,mul_one,norm_div,show ‖(2 : ℂ)‖ = 2 by norm_num]
  constructor <;> linarith [norm_add_le p q,norm_sub_le q p]

theorem denom_bound (hn : 2 ≤ n) (hz : ‖z‖ < 1/8) : 7/8 ≤ ‖(a n : ℂ) - z‖ := by
  have h := norm_sub_norm_le (a n : ℂ) z
  rw [norm_real,Real.norm_eq_abs,abs_of_pos (by linarith [a_gt hn])] at h
  linarith [a_gt hn]

theorem v_bound (hn : 2 ≤ n) (hz : ‖z‖ < 1/8) : ‖v n z‖ ≤ 8/7 := by
  rw [v,norm_inv,← one_div]
  have hd := denom_bound hn hz
  apply (div_le_iff₀ (by linarith)).mpr
  linarith

theorem arg_bound (hn : 2 ≤ n) (hz : ‖z‖ < 1/8) : |(arg n z).im| ≤ 1 := by
  have ha := a_gt hn
  have hd : (a n : ℂ) - z ≠ 0 := norm_pos_iff.mp (by linarith [denom_bound hn hz])
  have ha' : (a n : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by linarith)
  have he : arg n z - (↑(Real.pi / a n) : ℂ) = (↑(t n / a n) : ℂ) * z * v n z := by
    unfold arg t v
    push_cast
    field_simp
    ring
  have hr : t n / a n ≤ 7 := by
    rw [div_le_iff₀ (by linarith)]
    unfold t
    nlinarith [Real.pi_lt_d2]
  have hp : 0 ≤ t n / a n := div_nonneg (coefficients hn).1.le (by linarith)
  calc
    |(arg n z).im| = |(arg n z - (↑(Real.pi / a n) : ℂ)).im| := by simp only [sub_im,ofReal_im,sub_zero]
    _ ≤ ‖arg n z - (↑(Real.pi / a n) : ℂ)‖ := abs_im_le_norm _
    _ = (t n / a n) * ‖z‖ * ‖v n z‖ := by rw [he,norm_mul,norm_mul,norm_real,Real.norm_eq_abs,abs_of_nonneg hp]
    _ ≤ 7 * (1/8) * (8/7) := by gcongr; exact v_bound hn hz
    _ = 1 := by norm_num

theorem disc_bounds (hn : 2 ≤ n) (hz : ‖z‖ < 1/8) :
    ‖v n z‖ ≤ 8/7 ∧ ‖S n z‖ < 2 ∧ ‖C n z‖ < 2 ∧ R n z ≠ 0 ∧ ‖Q n z‖ ≤ 49/33 := by
  obtain ⟨hs,hc⟩ := trig_bounds (arg_bound hn hz)
  change ‖C n z‖ < 2 at hc
  have hv := v_bound hn hz
  obtain ⟨_,_,hp,hq⟩ := coefficients hn
  have hr : ‖R n z - 1‖ ≤ 16/49 := calc
    _ = c n * ‖v n z‖^2 * ‖C n z‖ := by
      rw [R,add_sub_cancel_left,norm_mul,norm_mul,norm_pow,norm_real,Real.norm_eq_abs,abs_of_pos hp]
    _ ≤ (1/8) * (8/7)^2 * 2 := by gcongr
    _ = 16/49 := by norm_num
  have hk : 33/49 ≤ ‖R n z‖ := by
    have e := norm_sub_norm_le (1:ℂ) (R n z)
    rw [norm_one,norm_sub_rev] at e
    linarith
  have hh : 0 < ‖R n z‖ := by linarith
  refine ⟨hv,hs,hc,norm_pos_iff.mp hh,?_⟩
  rw [Q,norm_inv,← one_div,div_le_iff₀ hh]
  linarith

end Pfaffian.Fixed
