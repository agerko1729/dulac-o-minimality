module

public import SharpPeriods.LegendreReflection

@[expose] public section

/-!
# A bounded Euler system for both Legendre charts

Use the first solution and the regular part of the logarithmic solution,
together with their Euler derivatives corrected for the logarithm. All four
entries may be scaled together. A fifth entry clears the denominator at one.
-/

noncomputable section

open Set Metric

namespace SharpPeriods.Legendre

set_option autoImplicit false

local notation "𝔻" => ball (0 : ℂ) 1

/-- At chart argument `z`, evaluate this vector at `x = 2z/3`. -/
def rules (x : ℂ) (w : Fin 5 → ℂ) : Fin 5 → ℂ :=
  ![x * w 0 ^ 2, w 2, x * w 0 * (w 1 / 4 + w 2), w 4 - w 1,
    x * w 0 * (w 3 / 4 + w 4) - w 2]

/-- A single tuple on the open unit interval with a bounded holomorphic
extension to the disc of radius `5/4` and fixed polynomial Euler rules. -/
structure EulerChain (g : Fin 5 → ℂ → ℂ) : Prop where
  holomorphic : ∀ i, DifferentiableOn ℂ (g i) (ball 0 (5 / 4))
  bounded : ∀ i z, z ∈ ball 0 (5 / 4) → ‖g i z‖ ≤ 6
  real : ∀ i (x : ℝ), x ∈ Ioo 0 1 → (g i x).im = 0
  euler : ∀ i z, z ∈ ball 0 (5 / 4) →
    z * deriv (g i) z = rules (2 * z / 3) (fun j => g j z) i

private def W (z : ℂ) := 1 / (1 - z)
private def B (z : ℂ) := z * deriv KC z
private def L (z : ℂ) := KC z * primitive z
private def M (z : ℂ) := B z * primitive z + KC z * weight z

private theorem W_diff : DifferentiableOn ℂ W 𝔻 :=
  (differentiableOn_const _).div ((differentiableOn_const _).sub differentiableOn_id)
    (fun _ hz => one_sub_ne hz)

private theorem B_diff : DifferentiableOn ℂ B 𝔻 :=
  differentiableOn_id.mul (KC_holomorphic.deriv isOpen_ball)

private theorem L_diff : DifferentiableOn ℂ L 𝔻 := KC_holomorphic.mul primitive_diff

private theorem M_diff : DifferentiableOn ℂ M 𝔻 :=
  (B_diff.mul primitive_diff).add (KC_holomorphic.mul weight_diff)

private theorem W_rule {z : ℂ} (hz : z ∈ 𝔻) : z * deriv W z = z * W z ^ 2 := by
  have hd := (hasDerivAt_const z 1).div ((hasDerivAt_const z 1).sub (hasDerivAt_id z))
    (one_sub_ne hz)
  rw [show deriv W z = _ from hd.deriv]
  dsimp [W]
  field_simp [one_sub_ne hz]
  ring

private theorem B_rule {z : ℂ} (hz : z ∈ 𝔻) :
    z * deriv B z = z * W z * (KC z / 4 + B z) := by
  have hd := (hasDerivAt_id z).mul
    ((KC_holomorphic.deriv isOpen_ball).differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
  rw [show deriv B z = _ from hd.deriv]
  dsimp [W, B]
  field_simp [one_sub_ne hz]
  linear_combination 4 * z * KC_ode hz

private theorem L_rule {z : ℂ} (hz : z ∈ 𝔻) : z * deriv L z = M z - KC z := by
  have h := isOpen_ball.mem_nhds hz
  have hd := (KC_holomorphic.differentiableAt h).hasDerivAt.mul
    (primitive_diff.differentiableAt h).hasDerivAt
  rw [show deriv L z = _ from hd.deriv]
  unfold M B
  linear_combination KC z * primitive_euler hz

private theorem weight_rule {z : ℂ} (hz : z ∈ 𝔻) :
    KC z * deriv weight z = weight z * (KC z * W z - 2 * deriv KC z) := by
  have hd := (hasDerivAt_const z (KC 0 ^ 2)).div
    (((hasDerivAt_const z 1).sub (hasDerivAt_id z)).mul
      ((KC_holomorphic.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt.pow 2))
    (mul_ne_zero (one_sub_ne hz) (pow_ne_zero _ (KC_ne_zero hz)))
  rw [show deriv weight z = _ from hd.deriv]
  dsimp [weight, W]
  field_simp [one_sub_ne hz, KC_ne_zero hz]
  ring

private theorem M_rule {z : ℂ} (hz : z ∈ 𝔻) :
    z * deriv M z = z * W z * (L z / 4 + M z) - B z := by
  have h := isOpen_ball.mem_nhds hz
  have hd := ((B_diff.differentiableAt h).hasDerivAt.mul
    (primitive_diff.differentiableAt h).hasDerivAt).add
    ((KC_holomorphic.differentiableAt h).hasDerivAt.mul
      (weight_diff.differentiableAt h).hasDerivAt)
  rw [show deriv M z = _ from hd.deriv]
  unfold L M
  have hb : B z = z * deriv KC z := rfl
  linear_combination primitive z * B_rule hz + B z * primitive_euler hz +
    z * weight_rule hz + weight z * hb

private def raw : Fin 5 → ℂ → ℂ := ![W, KC, B, L, M]

private theorem raw_diff (i : Fin 5) : DifferentiableOn ℂ (raw i) 𝔻 := by
  fin_cases i
  · exact W_diff
  · exact KC_holomorphic
  · exact B_diff
  · exact L_diff
  · exact M_diff

private theorem raw_rule {z : ℂ} (hz : z ∈ 𝔻) (i : Fin 5) :
    z * deriv (raw i) z = rules z (fun j => raw j z) i := by
  fin_cases i
  · exact W_rule hz
  · rfl
  · exact B_rule hz
  · exact L_rule hz
  · exact M_rule hz

private theorem raw_real {x : ℝ} (hx : x ∈ Ioo 0 1) (i : Fin 5) : (raw i x).im = 0 := by
  have hk : (KC x).im = 0 := by rw [KC_real hx.2]; rfl
  have h0 : (KC 0).im = 0 := by simpa using congrArg Complex.im (KC_real zero_lt_one)
  have hd : (deriv KC (x : ℂ)).im = 0 := by rw [KC_deriv_real hx]; rfl
  have hp : (primitive x).im = 0 := by rw [primitive_real hx]; rfl
  fin_cases i <;> simp [raw, W, B, L, M, weight, pow_two, Complex.div_im, hk, h0, hd, hp]

private theorem raw_bound : ∃ a : ℝ, 0 < a ∧
    ∀ (i : Fin 5) (z : ℂ), ‖z‖ ≤ 5 / 6 → ‖(a : ℂ) * raw i z‖ ≤ 1 := by
  have hc : ContinuousOn (fun z : ℂ => fun i => raw i z) (closedBall 0 (5 / 6)) :=
    continuousOn_pi.mpr fun i => (raw_diff i).continuousOn.mono (closedBall_subset_ball (by norm_num))
  obtain ⟨C, hC⟩ := (isCompact_closedBall _ _).exists_bound_of_continuousOn hc
  refine ⟨1 / (|C| + 1), by positivity, fun i z hz => ?_⟩
  have h := (norm_le_pi_norm (fun i => raw i z) i).trans (hC z (mem_closedBall_zero_iff.mpr hz))
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity),
    one_div_mul_eq_div, div_le_one (by positivity)]
  exact h.trans (by linarith [le_abs_self C])

private theorem W_bound {z : ℂ} (hz : ‖z‖ ≤ 5 / 6) : ‖W z‖ ≤ 6 := by
  have hl := norm_sub_norm_le (1 : ℂ) z
  rw [norm_one] at hl
  rw [W, norm_div, norm_one, div_le_iff₀ (by linarith : 0 < ‖1 - z‖)]
  linarith

private def factor (a : ℝ) (i : Fin 5) : ℂ := if i = 0 then 1 else a
private def scaled (a : ℝ) (i : Fin 5) (z : ℂ) : ℂ := factor a i * raw i (2 * z / 3)

private theorem factor_rule (a : ℝ) (z : ℂ) (w : Fin 5 → ℂ) (i : Fin 5) :
    factor a i * rules z w i = rules z (fun j => factor a j * w j) i := by
  fin_cases i <;> simp [rules, factor] <;> ring

private theorem chart_norm {z : ℂ} (hz : z ∈ ball 0 (5 / 4)) : ‖2 * z / 3‖ < 5 / 6 := by
  rw [mem_ball_zero_iff] at hz
  rw [norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_ofNat]
  linarith

private theorem chart_disc {z : ℂ} (hz : z ∈ ball 0 (5 / 4)) : 2 * z / 3 ∈ 𝔻 :=
  mem_ball_zero_iff.mpr ((chart_norm hz).trans (by norm_num))

theorem chart_interval {z : ℝ} (hz : z ∈ Ioo 0 1) : 2 * z / 3 ∈ Ioo 0 1 := by
  constructor <;> linarith [hz.1, hz.2]

private theorem chart_cast (z : ℝ) : 2 * (z : ℂ) / 3 = (↑(2 * z / 3 : ℝ) : ℂ) := by push_cast; rfl

private theorem scaled_deriv (a : ℝ) (i : Fin 5) {z : ℂ} (hz : z ∈ ball 0 (5 / 4)) :
    HasDerivAt (scaled a i) (factor a i * (deriv (raw i) (2 * z / 3) * (2 / 3))) z := by
  have hi : HasDerivAt (fun w : ℂ => 2 * w / 3) (2 / 3) z :=
    (((hasDerivAt_id z).const_mul 2).div_const 3).congr_deriv (by ring)
  have hd := ((raw_diff i).differentiableAt (isOpen_ball.mem_nhds (chart_disc hz))).hasDerivAt
  exact (hd.comp z hi).const_mul (factor a i)

private theorem scaled_chain : ∃ a : ℝ, 0 < a ∧ EulerChain (scaled a) := by
  obtain ⟨a, ha, hb⟩ := raw_bound
  refine ⟨a, ha, ?_, ?_, ?_, ?_⟩
  · exact fun i z hz => (scaled_deriv a i hz).differentiableAt.differentiableWithinAt
  · intro i z hz
    by_cases hi : i = 0
    · subst i
      simpa [scaled, factor, raw] using W_bound (chart_norm hz).le
    · rw [scaled, factor, ite_eq_right hi]
      exact (hb i _ (chart_norm hz).le).trans (by norm_num)
  · intro i x hx
    have h : (factor a i).im = 0 := by unfold factor; split <;> rfl
    rw [scaled, chart_cast, Complex.mul_im, h, raw_real (chart_interval hx)]
    ring
  · intro i z hz
    rw [(scaled_deriv a i hz).deriv]
    calc
      _ = factor a i * ((2 * z / 3) * deriv (raw i) (2 * z / 3)) := by ring
      _ = _ := by rw [raw_rule (chart_disc hz), factor_rule]; rfl

/-- One bounded holomorphic tuple and three real constants recover the two
real branches. There is just one logarithm in the second formula. -/
theorem charts : ∃ g : Fin 5 → ℂ → ℂ, EulerChain g ∧ ∃ A B C : ℝ, ∀ z ∈ Ioo 0 1,
    K (2 * z / 3) = A * (g 1 z).re ∧
    K (1 - 2 * z / 3) = B * (g 1 z).re + C * ((g 3 z).re + Real.log z * (g 1 z).re) := by
  obtain ⟨a, ha, hc⟩ := scaled_chain
  obtain ⟨b, c, he⟩ := reflection
  refine ⟨scaled a, hc, 1 / a, (b + c * Real.log (2 / 3)) / a, c / a, ?_⟩
  intro z hz
  have hx := chart_interval hz
  have h1 : (scaled a 1 z).re = a * K (2 * z / 3) := by
    change ((a : ℂ) * KC (2 * z / 3)).re = _
    rw [chart_cast, KC_real hx.2, ← Complex.ofReal_mul, Complex.ofReal_re]
  have h3 : (scaled a 3 z).re = a * (K (2 * z / 3) * (primitive (↑(2 * z / 3 : ℝ))).re) := by
    change ((a : ℂ) * L (2 * z / 3)).re = _
    rw [chart_cast, L, KC_real hx.2]
    simp only [Complex.mul_re, Complex.ofReal_im, Complex.ofReal_re, zero_mul, sub_zero]
  have hl : Real.log (2 * z / 3) = Real.log (2 / 3) + Real.log z := by
    rw [show 2 * z / 3 = (2 / 3) * z by ring, Real.log_mul (by norm_num) hz.1.ne']
  rw [h1, h3, he _ hx, hl]
  constructor
  · field_simp
  · field_simp
    ring

end SharpPeriods.Legendre
