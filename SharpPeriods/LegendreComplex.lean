module

public import SharpPeriods.Legendre
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Complex.SqrtDeriv

@[expose] public section

/-!
# The zero-free holomorphic branch on the unit disc

The angular kernel has positive real part throughout the disc. This makes
reduction of order possible on the entire disc in the second chart.
-/

noncomputable section

open Set MeasureTheory Metric Filter Topology

namespace SharpPeriods.Legendre

set_option autoImplicit false

local notation "𝔻" => ball (0 : ℂ) 1

private def rad (z : ℂ) (t : ℝ) : ℂ := 1 - z * (Real.sin t ^ 2 : ℝ)
private def recip (z : ℂ) : ℂ := (Complex.sqrt z)⁻¹

/-- Complex extension of the angular integral on the unit disc. -/
def KC (z : ℂ) : ℂ := ∫ t in (0 : ℝ)..Real.pi / 2, (Complex.sqrt (1 - z * (Real.sin t ^ 2 : ℝ)))⁻¹

private theorem rad_re {z : ℂ} (hz : z ∈ 𝔻) (t : ℝ) : 0 < (rad z t).re := by
  have hz' := (Complex.re_le_norm z).trans_lt (mem_ball_zero_iff.mp hz)
  simpa only [rad, Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero] using rad_pos hz' t

private theorem recip_diff : DifferentiableOn ℂ recip Complex.slitPlane := by
  intro z hz
  have hn : Complex.sqrt z ≠ 0 := by
    rw [sqrt_eq_exp (Complex.slitPlane_ne_zero hz)]
    exact Complex.exp_ne_zero _
  exact ((Complex.differentiableAt_sqrt hz).inv hn).differentiableWithinAt

private theorem kernel_cont {z : ℂ} (hz : z ∈ 𝔻) :
    Continuous (fun t => recip (rad z t)) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  have hs : rad z t ∈ Complex.slitPlane := Or.inl (rad_re hz t)
  exact (recip_diff.differentiableAt (Complex.isOpen_slitPlane.mem_nhds hs)).continuousAt.comp
    (show ContinuousAt (rad z) t by unfold rad; fun_prop)

theorem KC_holomorphic : DifferentiableOn ℂ KC 𝔻 := by
  let g := fun (z : ℂ) (t : ℝ) => deriv recip (rad z t) * -(Real.sin t ^ 2 : ℝ)
  have hg (p : ℂ × ℝ) (hp : p.1 ∈ 𝔻) :
      ContinuousAt (fun x : ℂ × ℝ => g x.1 x.2) p := by
    have hs : rad p.1 p.2 ∈ Complex.slitPlane := Or.inl (rad_re hp p.2)
    have hd := (recip_diff.deriv Complex.isOpen_slitPlane).differentiableAt
      (Complex.isOpen_slitPlane.mem_nhds hs)
    have hi : ContinuousAt (fun x : ℂ × ℝ => rad x.1 x.2) p := by unfold rad; fun_prop
    have hr := hd.continuousAt.comp_of_eq hi rfl
    exact hr.mul (show ContinuousAt (fun x : ℂ × ℝ => (-(Real.sin x.2 ^ 2 : ℝ) : ℂ)) p by fun_prop)
  have hd {z : ℂ} (hz : z ∈ 𝔻) (t : ℝ) :
      HasDerivAt (fun u => recip (rad u t)) (g z t) z := by
    have hs : rad z t ∈ Complex.slitPlane := Or.inl (rad_re hz t)
    have hi : HasDerivAt (fun u => rad u t) (-(Real.sin t ^ 2 : ℝ) : ℂ) z :=
      ((hasDerivAt_const z 1).sub ((hasDerivAt_id z).mul_const _)).congr_deriv (by simp)
    have hr := (recip_diff.differentiableAt (Complex.isOpen_slitPlane.mem_nhds hs)).hasDerivAt.comp z hi
    exact hr
  intro z hz
  exact (derive_angular_integral (f := fun u t => recip (rad u t))
    isOpen_ball kernel_cont hg hd hz).differentiableAt.differentiableWithinAt

theorem KC_ne_zero {z : ℂ} (hz : z ∈ 𝔻) : KC z ≠ 0 := by
  have hp (t : ℝ) : 0 < (recip (rad z t)).re := by
    have hh : 0 < (Complex.sqrt (rad z t)).re := by
      rw [Complex.sqrt, Complex.cpow_inv_two_re]
      exact Real.sqrt_pos.mpr (by linarith [rad_re hz t, norm_nonneg (rad z t)])
    have hn : Complex.sqrt (rad z t) ≠ 0 := fun he => by simp [he] at hh
    rw [recip, Complex.inv_re]
    exact div_pos hh (Complex.normSq_pos.mpr hn)
  have hc := kernel_cont hz
  have hr : 0 < (KC z).re := by
    change 0 < Complex.reCLM (∫ t in (0 : ℝ)..Real.pi / 2, recip (rad z t))
    rw [← Complex.reCLM.intervalIntegral_comp_comm (hc.intervalIntegrable _ _)]
    exact intervalIntegral.intervalIntegral_pos_of_pos
      ((Complex.continuous_re.comp hc).intervalIntegrable _ _) hp (by positivity)
  intro he
  simp [he] at hr

theorem KC_real {v : ℝ} (hv : v < 1) : KC v = (K v : ℂ) := by
  have he (t : ℝ) : recip (rad v t) = (1 / √(1 - v * Real.sin t ^ 2) : ℝ) := by
    have hp := (rad_pos hv t).le
    rw [recip, rad, ← Complex.ofReal_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub]
    have he : Complex.sqrt (↑(1 - v * Real.sin t ^ 2 : ℝ) : ℂ) = ↑√(1 - v * Real.sin t ^ 2) :=
      Complex.sqrt_of_nonneg (RCLike.ofReal_nonneg.mpr hp)
    rw [he, one_div, Complex.ofReal_inv]
  rw [(angular hv).2]
  change (∫ t in (0 : ℝ)..Real.pi / 2, recip (rad v t)) = _
  simp_rw [he]
  exact intervalIntegral.integral_ofReal

theorem real_mem_disc {x : ℝ} (hx : x ∈ Ioo 0 1) : (x : ℂ) ∈ 𝔻 := by
  simpa [mem_ball_zero_iff, abs_of_pos hx.1] using hx.2

private theorem restrict_deriv {f : ℝ → ℝ} {g : ℂ → ℂ} {x : ℝ} (hx : x ∈ Ioo 0 1)
    (he : ∀ {u : ℝ}, u ∈ Ioo 0 1 → g u = (f u : ℂ))
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableOn ℂ g 𝔻) :
    deriv g x = Complex.ofReal (deriv f x) := by
  have hd := (hg.differentiableAt (isOpen_ball.mem_nhds (real_mem_disc hx))).hasDerivAt.comp_ofReal
  exact hd.unique (hf.hasDerivAt.ofReal_comp.congr_of_eventuallyEq
    (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hx) (fun _ hu => he hu)))

theorem KC_deriv_real {x : ℝ} (hx : x ∈ Ioo 0 1) : deriv KC x = Complex.ofReal (deriv K x) :=
  restrict_deriv hx (fun h => KC_real h.2) (picard_fuchs hx.2).1 KC_holomorphic

/-- The real equation continues holomorphically across the disc, including zero. -/
theorem KC_ode {z : ℂ} (hz : z ∈ 𝔻) :
    z * (1 - z) * deriv (deriv KC) z + (1 - 2 * z) * deriv KC z - KC z / 4 = 0 := by
  let g := fun z : ℂ =>
    z * (1 - z) * deriv (deriv KC) z + (1 - 2 * z) * deriv KC z - KC z / 4
  have hd := KC_holomorphic.deriv isOpen_ball
  have hg : DifferentiableOn ℂ g 𝔻 := by
    have hdd := hd.deriv isOpen_ball
    have h := KC_holomorphic
    unfold g
    fun_prop
  have he (x : ℝ) (hx : x ∈ Ioo 0 1) : g x = 0 := by
    obtain ⟨_, h, h'⟩ := picard_fuchs hx.2
    have hdd := restrict_deriv hx KC_deriv_real h hd
    unfold g
    rw [hdd, KC_deriv_real hx, KC_real hx.2]
    exact_mod_cast h'
  have hcl : (0 : ℂ) ∈ closure ({z | g z = 0} \ {0}) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨x, hx, hx'⟩ := exists_between (lt_min hε zero_lt_one)
    refine ⟨(x : ℂ), ⟨he x ⟨hx, (lt_min_iff.mp hx').2⟩, by simpa using hx.ne'⟩, ?_⟩
    simpa [abs_of_pos hx] using (lt_min_iff.mp hx').1
  exact (hg.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_mem_closure
    analyticOnNhd_const (convex_ball _ _).isPreconnected (mem_ball_self zero_lt_one) hcl hz

end SharpPeriods.Legendre
