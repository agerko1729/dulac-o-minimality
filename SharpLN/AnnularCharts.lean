module

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Strip and cut substitutions

Domain estimates for the complex charts of §§4.2 and 4.4 of
`papers/sharp-ln/paper.tex`. The bounds control both a coordinate
and its reciprocal times the inner radius. We also prove the
one-variable chain rules, applied with other coordinates frozen.
-/

set_option autoImplicit false

namespace SharpLN.AnnularCharts

/-- The enlarged disc radius `Λ β`. -/
noncomputable def radius (b : ℝ) : ℝ := (1 + b / 8) * (b / 10)

theorem radius_bounds {b : ℝ} (hb : 0 < b) (hb' : b ≤ 1 / 100) :
    0 < radius b ∧ radius b ≤ b / 8 := by
  unfold radius
  constructor
  · positivity
  · nlinarith

private theorem exp_radius {b : ℝ} (hb : 0 < b) (hb' : b ≤ 1 / 100) :
    Real.exp (radius b) ≤ 1 + b / 4 := by
  have hr := (radius_bounds hb hb').2
  have he : 1 - radius b ≤ 1 / Real.exp (radius b) := by
    rw [one_div, ← Real.exp_neg]
    linarith only [Real.add_one_le_exp (-radius b)]
  have hmul := (le_div_iff₀ (Real.exp_pos _)).mp he
  have h₁ : 1 ≤ (1 - b / 8) * (1 + b / 4) := by nlinarith
  have h₂ : (1 - b / 8) * Real.exp (radius b) ≤ 1 :=
    (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le).trans hmul
  exact le_of_mul_le_mul_left (h₂.trans h₁) (by linarith)

theorem phase_room {b : ℝ} (hb : 0 < b) (hb' : b ≤ 1 / 100) :
    (1 + 3 * b) * (1 + b / 8) * Real.exp (radius b) < 1 + 4 * b := by
  calc
    _ ≤ (1 + 7 * b / 2) * (1 + b / 4) :=
      mul_le_mul (by nlinarith) (exp_radius hb hb') (by positivity) (by positivity)
    _ < _ := by nlinarith

/-- On any translated disc of a normalized strip, the reciprocal
entry is bounded by three regardless of the scale `ρ`. -/
theorem strip_room {b ρ a : ℝ} {u₀ u : ℂ} (hb : 0 < b) (hb' : b ≤ 1 / 100)
    (hρ : 0 < ρ) (hρ' : ρ ≤ 1 + 2 * b)
    (hlo : Real.exp (-1) ≤ ‖u₀‖) (hhi : ‖u₀‖ ≤ 1) (ha : a / (ρ * ‖u₀‖) ≤ 1 + 2 * b)
    (hd : ‖u - u₀‖ ≤ radius b) :
    1 / 3 < ‖u‖ ∧ ‖u⁻¹‖ < 3 ∧ ρ * ‖u‖ < 1 + 3 * b ∧
      a / (ρ * ‖u‖) ≤ (1 + 2 * b) / (1 - 3 * radius b) ∧
      (1 + 2 * b) / (1 - 3 * radius b) < 1 + 3 * b := by
  obtain ⟨hr, hr'⟩ := radius_bounds hb hb'
  have hl : ‖u₀‖ - ‖u‖ ≤ radius b := by
    apply le_trans (norm_sub_norm_le _ _)
    rwa [norm_sub_rev]
  have hu : ‖u‖ - ‖u₀‖ ≤ radius b := (norm_sub_norm_le _ _).trans hd
  have hbase : (9 : ℝ) / 25 < ‖u₀‖ := by
    linarith only [Real.exp_neg_one_gt_d9, hlo]
  have hlow : 1 / 3 < ‖u‖ := by linarith
  have hd₁ : 0 < 1 - 3 * radius b := by linarith
  have hu₀ : 0 < ‖u₀‖ := by linarith
  have hup : 0 < ‖u‖ := by linarith
  refine ⟨hlow, ?_, ?_, ?_, ?_⟩
  · rw [norm_inv, ← one_div]
    exact (div_lt_iff₀ hup).mpr (by linarith)
  · calc
      _ ≤ (1 + 2 * b) * (1 + b / 8) :=
        mul_le_mul hρ' (by linarith) (by positivity) (by linarith)
      _ < _ := by nlinarith only [hb, hb']
  · have hu' : ‖u₀‖ * (1 - 3 * radius b) ≤ ‖u‖ := by
      nlinarith only [hbase, hr, hl]
    apply (div_le_div_iff₀ (mul_pos hρ hup) hd₁).mpr
    calc
      _ ≤ ((1 + 2 * b) * (ρ * ‖u₀‖)) * (1 - 3 * radius b) :=
        mul_le_mul_of_nonneg_right ((div_le_iff₀ (mul_pos hρ hu₀)).mp ha) hd₁.le
      _ = (1 + 2 * b) * (ρ * (‖u₀‖ * (1 - 3 * radius b))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu' hρ.le) (by linarith)
  · apply (div_lt_iff₀ hd₁).mpr
    calc
      _ < (1 + 3 * b) * (1 - 3 * (b / 8)) := by nlinarith only [hb, hb']
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by linarith)

/-- Both turn directions satisfy this estimate, with `c = I` or `-I`.
The real center of the angle disc drops out. -/
theorem turn_bounds {θ₀ r : ℝ} {c θ : ℂ} (hc : c.re = 0) (hc' : ‖c‖ ≤ 1)
    (hθ : ‖θ - (θ₀ : ℂ)‖ ≤ r) :
    ‖Complex.exp (c * θ)‖ ≤ Real.exp r ∧ ‖(Complex.exp (c * θ))⁻¹‖ ≤ Real.exp r := by
  have h : |(c * θ).re| ≤ r := by
    calc
      _ = |(c * (θ - (θ₀ : ℂ))).re| := by simp [mul_sub, Complex.mul_re, hc]
      _ ≤ ‖c * (θ - (θ₀ : ℂ))‖ := Complex.abs_re_le_norm _
      _ ≤ ‖θ - (θ₀ : ℂ)‖ := by
        rw [norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) hc'
      _ ≤ r := hθ
  rw [norm_inv, Complex.norm_exp, ← Real.exp_neg]
  exact ⟨Real.exp_le_exp.mpr (le_of_abs_le h),
    Real.exp_le_exp.mpr ((neg_le_abs _).trans h)⟩

/-- Enlarged annular coordinates in the reflected cut charts. The
inner radius may be arbitrarily small, even zero for a puncture. -/
theorem polar_room {b a θ₀ : ℝ} {t θ c : ℂ}
    (hb : 0 < b) (hb' : b ≤ 1 / 100)
    (ht : t ≠ 0) (ht' : ‖t‖ ≤ (1 + 3 * b) * (1 + b / 8))
    (ha : ‖(a : ℂ) / t‖ ≤ (1 + 3 * b) * (1 + b / 8))
    (hc : c.re = 0) (hc' : ‖c‖ ≤ 1) (hθ : ‖θ - (θ₀ : ℂ)‖ ≤ radius b) :
    t * Complex.exp (c * θ) ≠ 0 ∧ ‖t * Complex.exp (c * θ)‖ < 1 + 4 * b ∧
    ‖(a : ℂ) / (t * Complex.exp (c * θ))‖ < 1 + 4 * b := by
  obtain ⟨hu, hv⟩ := turn_bounds hc hc' hθ
  have hp := phase_room hb hb'
  refine ⟨mul_ne_zero ht (Complex.exp_ne_zero _), ?_, ?_⟩
  · rw [norm_mul]
    exact lt_of_le_of_lt (mul_le_mul ht' hu (by positivity) (by positivity)) hp
  · rw [← div_div, div_eq_mul_inv, norm_mul]
    exact lt_of_le_of_lt (mul_le_mul ha hv (by positivity) (by positivity)) hp

/-- Cartesian variables in the cut charts, again with either sign. -/
theorem cartesian_room {b : ℝ} {u v u₀ v₀ c : ℂ}
    (hb : 0 < b) (hb' : b ≤ 1 / 100) (hc : ‖c‖ ≤ 1)
    (hcenter : ‖u₀ + c * v₀‖ ≤ 1 + 3 * b)
    (hu : ‖u - u₀‖ ≤ radius b) (hv : ‖v - v₀‖ ≤ radius b) :
    ‖u + c * v‖ < 1 + 4 * b := by
  have hr := (radius_bounds hb hb').2
  have hv' : ‖c * (v - v₀)‖ ≤ radius b := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hc).trans hv
  calc
    _ = ‖(u₀ + c * v₀) + ((u - u₀) + c * (v - v₀))‖ := by congr 1; ring
    _ ≤ ‖u₀ + c * v₀‖ + (‖u - u₀‖ + ‖c * (v - v₀)‖) :=
      (norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
    _ < _ := by linarith

/-- The new ordinary rule contains the bounded entry `u⁻¹`.
There is no `ρ⁻¹` in the rule. -/
theorem strip_derivative {G : ℂ → ℂ} {u ρ g P : ℂ} (hu : u ≠ 0)
    (hg : HasDerivAt G g (ρ * u)) (hrule : (ρ * u) * g = P) :
    HasDerivAt (fun x => G (ρ * x)) (u⁻¹ * P) u := by
  refine (hg.comp u (hasDerivAt_const_mul ρ)).congr_deriv ?_
  rw [← hrule]
  field_simp

theorem reciprocal_derivative {u : ℂ} (hu : u ≠ 0) :
    HasDerivAt (fun x => x⁻¹) (-(u⁻¹) ^ 2) u := by
  simpa only [inv_pow] using hasDerivAt_inv hu

/-- In the radial variable the Euler derivative is unchanged. -/
theorem radial_derivative {G : ℂ → ℂ} {t c g P : ℂ}
    (hg : HasDerivAt G g (t * c)) (hrule : (t * c) * g = P) :
    HasDerivAt (fun x => G (x * c)) (g * c) t ∧ t * (g * c) = P := by
  refine ⟨hg.comp t (hasDerivAt_mul_const c), ?_⟩
  rw [← hrule]
  ring

/-- In the angular variable the ordinary derivative is `±i` times
the Euler derivative. -/
theorem angular_derivative {G : ℂ → ℂ} {t θ c g P : ℂ}
    (hg : HasDerivAt G g (t * Complex.exp (c * θ)))
    (hrule : (t * Complex.exp (c * θ)) * g = P) :
    HasDerivAt (fun z => G (t * Complex.exp (c * z))) (c * P) θ := by
  have hf := (hasDerivAt_const_mul (x := θ) c).cexp.const_mul t
  refine (hg.comp θ hf).congr_deriv ?_
  rw [← hrule]
  ring

end SharpLN.AnnularCharts
