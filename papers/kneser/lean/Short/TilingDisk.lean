import Mathlib.Analysis.Complex.BorelCaratheodory

/-! Borel–Carathéodory near a lower limit of the imaginary part. -/
noncomputable section
open Set Metric Filter
open scoped Topology
namespace Short.Kneser

theorem disk_oscillation {c a b : ℂ} {R ε l : ℝ}
    (hR : 0 < R) (hε : 0 < ε) {f : ℂ → ℂ} (hd : DifferentiableOn ℂ f (ball c R))
    (hl : ∀ z ∈ ball c R, l-ε ≤ (f z).im) (ha : a ∈ ball c (R/8)) (hb : b ∈ ball c (R/8))
    (hu : (f a).im ≤ l+ε) : ‖f b - f a‖ ≤ 4*ε := by
  let g := fun z : ℂ => Complex.I * (f (z+a) - f a)
  have hh (z : ℂ) (hz : z ∈ ball (0 : ℂ) (R/2)) : z+a ∈ ball c R := by
    have h := dist_triangle (z+a) a c
    rw [show dist (z+a) a = ‖z‖ by simp [dist_eq_norm]] at h
    rw [mem_ball_zero_iff] at hz
    exact show dist (z+a) c < R by linarith [mem_ball.mp ha]
  have hg : DifferentiableOn ℂ g (ball 0 (R/2)) := by
    have h := hd.comp (show DifferentiableOn ℂ (fun z => z+a) (ball 0 (R/2)) by fun_prop) hh
    exact (h.sub_const _).const_mul _
  have hm : MapsTo g (ball 0 (R/2)) {z | z.re ≤ 2*ε} := by
    intro z hz
    change (g z).re ≤ 2*ε
    simp only [g, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.sub_im, zero_mul, one_mul]
    linarith [hl _ (hh _ hz)]
  have hdab : ‖b-a‖ ≤ R/4 := by
    rw [← dist_eq_norm]
    have ht := dist_triangle b c a
    rw [dist_comm c a] at ht
    linarith [mem_ball.mp ha, mem_ball.mp hb]
  have hz : b-a ∈ ball (0 : ℂ) (R/2) := mem_ball_zero_iff.mpr (by linarith)
  have hx := Complex.borelCaratheodory_zero (by linarith : 0 < 2*ε) hg hm
    (by linarith : 0 < R/2) hz (by simp [g])
  simp only [g, sub_add_cancel, norm_mul, Complex.norm_I, one_mul] at hx
  apply hx.trans
  rw [div_le_iff₀ (by linarith : 0 < R/2 - ‖b-a‖)]
  nlinarith

theorem localized_flat {f : ℕ → ℂ → ℂ} {l : ℝ} {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hd : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, DifferentiableOn ℂ (f n) (ball c r) ∧
      ∀ z ∈ ball c r, l - ε ≤ (f n z).im)
    {a b : ℕ → ℂ} (ha : ∀ᶠ n in atTop, a n ∈ ball c (r/8))
    (hb : ∀ᶠ n in atTop, b n ∈ ball c (r/8))
    (hi : Tendsto (fun n => (f n (a n)).im) atTop (𝓝 l)) :
    Tendsto (fun n => f n (b n) - f n (a n)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hp : 0 < ε/5 := by linarith
  filter_upwards [hd _ hp, ha, hb, hi.eventually_lt_const (lt_add_of_pos_right l hp)]
    with n hn hna hnb hnc
  rw [dist_zero_right]
  exact (disk_oscillation hr hp hn.1 hn.2 hna hnb hnc.le).trans_lt (by linarith)

end Short.Kneser
