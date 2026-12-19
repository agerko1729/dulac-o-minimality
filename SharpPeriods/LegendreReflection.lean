module

public import SharpPeriods.LegendreComplex

@[expose] public section

/-!
# Removing the logarithm at the other end of the interval

The weighted Wronskian is constant. Dividing by the first solution reduces
the equation for the reflected solution to a single integration. Subtracting
the pole from that integrand gives a holomorphic primitive on the unit disc.
-/

noncomputable section

open Set Metric

namespace SharpPeriods.Legendre

set_option autoImplicit false

local notation "𝔻" => ball (0 : ℂ) 1

/-- The numerator in the reduction-of-order integrand, normalized to one at zero. -/
def weight (z : ℂ) : ℂ := KC 0 ^ 2 / ((1 - z) * KC z ^ 2)

private def realWeight (x : ℝ) : ℝ := K 0 ^ 2 / ((1 - x) * K x ^ 2)

theorem one_sub_ne {z : ℂ} (hz : z ∈ 𝔻) : 1 - z ≠ 0 := by
  intro he
  rw [← sub_eq_zero.mp he] at hz
  simp at hz

theorem weight_diff : DifferentiableOn ℂ weight 𝔻 :=
  (differentiableOn_const _).div
    ((differentiableOn_const _).sub differentiableOn_id |>.mul (KC_holomorphic.pow 2))
    (fun _ hz => mul_ne_zero (one_sub_ne hz) (pow_ne_zero _ (KC_ne_zero hz)))

private theorem weight_zero : weight 0 = 1 := by
  simp [weight, KC_ne_zero (mem_ball_self zero_lt_one)]

private theorem weight_real {x : ℝ} (hx : x < 1) : weight x = (realWeight x : ℂ) := by
  have h0 : KC 0 = (K 0 : ℂ) := by simpa using KC_real zero_lt_one
  unfold weight realWeight
  rw [KC_real hx, h0]
  push_cast
  rfl

theorem primitive_exists : ∃ p : ℂ → ℂ, p (↑(1 / 2 : ℝ)) = 0 ∧
    ∀ z ∈ 𝔻, HasDerivAt p (dslope weight 0 z) z := by
  have hd := (Complex.differentiableOn_dslope (ball_mem_nhds 0 zero_lt_one)).mpr weight_diff
  exact hd.isExactOn_ball.with_val_at _ _

/-- Primitive of the regular part of the integrand with value zero at one half. -/
def primitive : ℂ → ℂ := primitive_exists.choose

theorem primitive_diff : DifferentiableOn ℂ primitive 𝔻 :=
  fun z hz => (primitive_exists.choose_spec.2 z hz).differentiableAt.differentiableWithinAt

theorem primitive_euler {z : ℂ} (hz : z ∈ 𝔻) : z * deriv primitive z = weight z - 1 := by
  rw [show deriv primitive z = dslope weight 0 z from (primitive_exists.choose_spec.2 z hz).deriv]
  simpa only [sub_zero, smul_eq_mul, weight_zero] using sub_smul_dslope weight 0 z

private theorem primitive_real_deriv {x : ℝ} (hx : x ∈ Ioo 0 1) :
    HasDerivAt primitive (↑((realWeight x - 1) / x) : ℂ) x := by
  have hm := real_mem_disc hx
  refine (primitive_diff.differentiableAt (isOpen_ball.mem_nhds hm)).hasDerivAt.congr_deriv ?_
  rw [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_one, ← weight_real hx.2,
    eq_div_iff (by exact_mod_cast hx.1.ne' : (x : ℂ) ≠ 0), mul_comm]
  exact primitive_euler hm

private theorem constant {f : ℝ → ℝ} (hf : ∀ x ∈ Ioo 0 1, HasDerivAt f 0 x) {x : ℝ}
    (hx : x ∈ Ioo 0 1) : f x = f (1 / 2) :=
  isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun x hx => (hf x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (hf x hx).deriv) hx (by norm_num)

theorem primitive_real {x : ℝ} (hx : x ∈ Ioo 0 1) :
    primitive x = ((primitive x).re : ℂ) := by
  have hi (u : ℝ) (hu : u ∈ Ioo 0 1) : HasDerivAt (fun t : ℝ => (primitive t).im) 0 u := by
    have hd := (primitive_real_deriv hu).comp_ofReal
    exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt u hd
  have h := constant hi hx
  have h0 : primitive (↑(1 / 2 : ℝ)) = 0 := primitive_exists.choose_spec.1
  apply Complex.ext
  · rfl
  · simpa only [h0, Complex.zero_im, Complex.ofReal_im] using h

private def wronskian (x : ℝ) :=
  x * (1 - x) * (K x * (-deriv K (1 - x)) - K (1 - x) * deriv K x)

private theorem wronskian_deriv (x : ℝ) (hx : x ∈ Ioo 0 1) :
    HasDerivAt wronskian 0 x := by
  obtain ⟨h, hd, he⟩ := picard_fuchs hx.2
  obtain ⟨h', hd', he'⟩ := picard_fuchs (sub_lt_self 1 hx.1)
  have hr := (hasDerivAt_const x 1).sub (hasDerivAt_id x)
  have h1 := h.hasDerivAt.mul (hd'.hasDerivAt.comp x hr).neg
  have h2 := (h'.hasDerivAt.comp x hr).mul hd.hasDerivAt
  refine (((hasDerivAt_id x).mul hr).mul (h1.sub h2)).congr_deriv ?_
  dsimp only [Pi.sub_apply, Pi.mul_apply, Pi.neg_apply, Function.comp_apply, id_eq]
  linear_combination K x * he' - K (1 - x) * he

/-- Single constants work up to both endpoints of the entire open interval. -/
theorem reflection : ∃ a b : ℝ, ∀ x ∈ Ioo 0 1,
    K (1 - x) = K x * (a + b * ((primitive x).re + Real.log x)) := by
  let b := wronskian (1 / 2) / K 0 ^ 2
  let f := fun x : ℝ => K (1 - x) / K x - b * ((primitive x).re + Real.log x)
  have hf (x : ℝ) (hx : x ∈ Ioo 0 1) : HasDerivAt f 0 x := by
    have hk := (K_pos hx.2).ne'
    have hr := (hasDerivAt_const x 1).sub (hasDerivAt_id x)
    have h := (picard_fuchs hx.2).1.hasDerivAt
    have h' := (picard_fuchs (sub_lt_self 1 hx.1)).1.hasDerivAt.comp x hr
    have hp := (primitive_real_deriv hx).real_of_complex
    refine ((h'.div h hk).sub ((hp.add (Real.hasDerivAt_log hx.1.ne')).const_mul b)).congr_deriv ?_
    dsimp only [Pi.sub_apply, Function.comp_apply, id_eq, Complex.ofReal_re, b]
    rw [← constant wronskian_deriv hx]
    unfold wronskian realWeight
    field_simp [hk, hx.1.ne', (sub_pos.mpr hx.2).ne', (K_pos zero_lt_one).ne']
    ring
  refine ⟨f (1 / 2), b, fun x hx => ?_⟩
  rw [← constant hf hx]
  unfold f
  rw [sub_add_cancel]
  field_simp [(K_pos hx.2).ne']

end SharpPeriods.Legendre
