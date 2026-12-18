import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Pole separation and the removable error of a Cauchy kernel
under the exponential change of variable.

The integration circle has radius `r = 1/1000`. Its two arcs overlap
where `|Re u| ≤ r/4`. Poles at `u` for the left arc and `exp u`
for the right arc stay a positive distance from the tube of radius
`r/10` around `[0,1]`. The difference of Cauchy kernels at the
seam has a removable singularity. Two divided differences of exp
give an explicit formula for the continuation. -/

noncomputable section
namespace Short.Seed
open Set Filter Metric Complex
open scoped Topology
set_option autoImplicit false

def circle : Set ℂ := sphere 0 (1/1000)
def disc : Set ℂ := ball 0 (1/500)
def tube : Set ℂ := ⋃ x : Icc (0 : ℝ) 1, ball (x.1 : ℂ) (1/10000)
def right : Set ℂ := {u | -(1/4000) ≤ u.re}
def left : Set ℂ := {u | u.re ≤ 1/4000}

theorem circle_norm {u : ℂ} (hu : u ∈ circle) : ‖u‖ = 1/1000 :=
  mem_sphere_zero_iff_norm.mp hu

theorem disc_norm {w : ℂ} (hw : w ∈ disc) : ‖w‖ < 1/500 :=
  mem_ball_zero_iff.mp hw

theorem small_disc : closedBall (0 : ℂ) (1/1000) ⊆ disc :=
  closedBall_subset_ball (by norm_num)

theorem circle_disc : circle ⊆ disc := sphere_subset_closedBall.trans small_disc

theorem open_tube : IsOpen tube := isOpen_iUnion fun _ ↦ isOpen_ball

theorem ball_tube {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    ball (x : ℂ) (1/10000) ⊆ tube :=
  subset_iUnion (fun t : Icc (0 : ℝ) 1 ↦ ball (t.1 : ℂ) (1/10000)) ⟨x, hx⟩

theorem real_tube {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : (x : ℂ) ∈ tube :=
  ball_tube hx (mem_ball_self (by norm_num))

theorem between (a b c : ℂ) : ‖a - c‖ ≤ ‖a - b‖ + ‖b - c‖ := by
  simpa only [dist_eq_norm] using dist_triangle a b c

theorem small_exp {w : ℂ} (hw : w ∈ disc) : ‖exp w - 1‖ ≤ 1/100 := by
  have h := disc_norm hw
  have he := norm_exp_sub_one_sub_id_le (x := w) (by linarith)
  have ht := norm_sub_norm_le (exp w - 1) w
  nlinarith [norm_nonneg w]

theorem exp_bound {u : ℂ} (hu : u ∈ circle) : ‖exp u‖ ≤ 2 := by
  have h := small_exp (circle_disc hu)
  have ht := norm_sub_norm_le (exp u) 1
  rw [norm_one] at ht
  linarith

theorem away_disc {u w : ℂ} (hu : u ∈ disc) (hw : w ∈ disc) :
    1/2 ≤ ‖exp u - w‖ := by
  have h := small_exp hu
  have h' := disc_norm hw
  have ht := norm_sub_norm_le (1 : ℂ) (exp u)
  rw [norm_one, norm_sub_rev] at ht
  linarith [norm_sub_norm_le (exp u) w]

theorem away_left_aux {u : ℂ} {x : ℝ} (hu : u ∈ circle) (hl : u ∈ left) (hx : 0 ≤ x) :
    3/8000 ≤ ‖u - (x : ℂ)‖ := by
  have h := norm_sub_norm_le u (x : ℂ)
  rw [circle_norm hu, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx] at h
  have ht := re_le_norm ((x : ℂ)-u)
  rw [sub_re, ofReal_re, norm_sub_rev] at ht
  change u.re ≤ 1/4000 at hl
  linarith

theorem away_left {z u : ℂ} (hz : z ∈ tube) (hu : u ∈ circle ∩ left) :
    1/5000 ≤ ‖u-z‖ := by
  obtain ⟨⟨x,hx⟩,hz⟩ := mem_iUnion.mp hz
  have h := away_left_aux hu.1 hu.2 hx.1
  have h' : ‖z-(x : ℂ)‖ < 1/10000 := by simpa [dist_eq_norm] using hz
  linarith [between u z x]

theorem away_right {z u : ℂ} (hz : z ∈ tube) (hu : u ∈ circle ∩ right) :
    1/5000 ≤ ‖exp u-z‖ := by
  obtain ⟨⟨x,hx⟩,hz⟩ := mem_iUnion.mp hz
  have h' : ‖z-(x : ℂ)‖ < 1/10000 := by simpa [dist_eq_norm] using hz
  have hu' := circle_norm hu.1
  have h : 3/8000 ≤ ‖1+u-(x : ℂ)‖ := by
    have h₁ : -u ∈ circle := mem_sphere_zero_iff_norm.mpr (by rwa [norm_neg])
    have h₂ : -u ∈ left := by
      change -u.re ≤ 1/4000
      have hh : -(1/4000) ≤ u.re := hu.2
      linarith
    rw [← norm_neg, show -(1+u-(x : ℂ)) = -u - ↑(1-x) by push_cast; ring]
    exact away_left_aux h₁ h₂ (sub_nonneg.mpr hx.2)
  have he := norm_exp_sub_one_sub_id_le (x := u) (by linarith)
  rw [hu', sub_sub, norm_sub_rev] at he
  linarith [between (1+u) (exp u) x, between (exp u) z x]

def S : ℂ → ℂ := dslope exp 0
def G : ℂ → ℂ := dslope S 0
def H (v : ℂ) : ℂ := 1 - G v / S v

theorem diff_S : Differentiable ℂ S :=
  differentiableOn_univ.mp
    ((differentiableOn_dslope univ_mem).mpr differentiable_exp.differentiableOn)

theorem diff_G : Differentiable ℂ G :=
  differentiableOn_univ.mp
    ((differentiableOn_dslope univ_mem).mpr diff_S.differentiableOn)

theorem S_zero : S 0 = 1 := by simp [S]

theorem S_eq (v : ℂ) : v * S v = exp v - 1 := by
  simpa [S] using sub_smul_dslope exp 0 v

theorem G_eq (v : ℂ) : v * G v = S v - 1 := by
  simpa [G, S_zero] using sub_smul_dslope S 0 v

theorem G_bound' {v : ℂ} (hn : v ≠ 0) (hv : ‖v‖ ≤ 1) : ‖G v‖ ≤ 1 := by
  have he : v ^ 2 * G v = exp v - 1 - v := by
    rw [pow_two, mul_assoc, G_eq, mul_sub, S_eq, mul_one]
  have h := norm_exp_sub_one_sub_id_le hv
  rw [← he, norm_mul, norm_pow] at h
  exact (mul_le_mul_iff_of_pos_left (pow_pos (norm_pos_iff.mpr hn) 2)).mp (by simpa using h)

theorem G_bound {v : ℂ} (hv : ‖v‖ ≤ 1) : ‖G v‖ ≤ 1 := by
  by_cases h : v ≠ 0
  · exact G_bound' h hv
  have : v = 0 := not_ne_iff.mp h
  subst v
  apply le_of_tendsto (x := 𝓝[≠] (0 : ℂ)) ((diff_G 0).continuousAt.norm.mono_left
    nhdsWithin_le_nhds)
  filter_upwards [eventually_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0 : ℂ) zero_lt_one)] with w hn hw
  exact G_bound' hn (mem_ball_zero_iff.mp hw).le

theorem S_bound {v : ℂ} (hv : ‖v‖ ≤ 1/2) : 1/2 ≤ ‖S v‖ := by
  have ht := norm_sub_norm_le (1 : ℂ) (S v)
  rw [norm_one, norm_sub_rev, ← G_eq, norm_mul] at ht
  have hg := G_bound (v := v) (by linarith)
  nlinarith [norm_nonneg v]

theorem H_bound {v : ℂ} (hv : ‖v‖ ≤ 1/2) : ‖H v‖ ≤ 3 := by
  have hs := S_bound hv
  have hg := G_bound (v := v) (by linarith)
  have h : ‖G v / S v‖ ≤ 2 := by
    rw [norm_div, div_le_iff₀ (by linarith : 0 < ‖S v‖)]
    linarith
  unfold H
  have ht := norm_sub_le (1 : ℂ) (G v / S v)
  rw [norm_one] at ht
  linarith

theorem H_analytic {v : ℂ} (hv : ‖v‖ ≤ 1/2) : AnalyticAt ℂ H v := by
  have hs : S v ≠ 0 := norm_pos_iff.mp (by linarith [S_bound hv])
  exact analyticAt_const.sub ((diff_G.analyticAt v).div (diff_S.analyticAt v) hs)

theorem H_eq {u w : ℂ} (hne : u ≠ w) (hb : ‖u-w‖ ≤ 1/2) :
    exp u / (exp u - exp w) - (u-w)⁻¹ = H (u-w) := by
  let v := u-w
  have hv : v ≠ 0 := sub_ne_zero.mpr hne
  have hs : S v ≠ 0 := norm_pos_iff.mp (by linarith [S_bound hb])
  have h : exp u = exp v * exp w := by rw [← exp_add, sub_add_cancel]
  change exp u / (exp u - exp w) - v⁻¹ = 1 - G v / S v
  have he : exp u - exp w = v * S v * exp w := by rw [h, S_eq]; ring
  rw [he, h, mul_div_mul_right _ _ (exp_ne_zero w)]
  field_simp
  linear_combination -(S_eq v) + G_eq v

end Short.Seed
