import Short.SeamAvg

noncomputable section
namespace Short.Kneser.Seam
open Complex Set Filter MeasureTheory
open scoped Topology Interval
set_option autoImplicit false

variable {L : ℂ} (hL : IsUpperFixed L) {t y : ℝ}

@[simp] theorem u_left : u L (-L.im) = star L := rfl
@[simp] theorem u_right : u L L.im = L := rfl
theorem u_im_eq {z : ℂ} (he : z.re = L.re) : u L z.im = z := Complex.ext he.symm rfl
include hL

theorem u_Ioo_of {z : ℂ} (he : z.re = L.re) (hz : ‖z‖ < ‖L‖) :
    z.im ∈ Ioo (-L.im) L.im := by
  have hn : ‖z‖^2 < ‖L‖^2 := by nlinarith [norm_nonneg z]
  simp only [Complex.sq_norm, Complex.normSq_apply,he] at hn
  constructor <;> nlinarith [hL.pos]

theorem edge_le : -L.im ≤ L.im := by linarith [hL.pos]

theorem u_norm_le (ht : t ∈ Icc (-L.im) L.im) : ‖u L t‖ ≤ ‖L‖ := by
  have h : ‖u L t‖^2 ≤ ‖L‖^2 := by
    simp only [Complex.sq_norm, Complex.normSq_apply, u_re, u_im]
    nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (show 0 ≤ L.im + t by linarith [ht.1])]
  nlinarith [norm_nonneg (u L t), norm_nonneg L]

theorem u_mem (ht : t ∈ Ioo (-L.im) L.im) : u L t ∈ tile L.re := by
  refine ⟨le_rfl, ?_⟩
  rw [← hL.radius]
  have h : ‖u L t‖^2 < ‖L‖^2 := by
    simp only [Complex.sq_norm, Complex.normSq_apply, u_re, u_im]
    nlinarith [mul_pos (sub_pos.mpr ht.2) (show 0 < L.im + t by linarith [ht.1])]
  nlinarith [norm_nonneg (u L t), norm_nonneg L]

theorem exp_u_left : exp (u L (-L.im)) = u L (-L.im) := by
  rw [u_left, star_def, exp_conj, hL.fixed]

theorem exp_u_right : exp (u L L.im) = u L L.im := hL.fixed

theorem exp_u_re (ht : t ∈ Ioo (-L.im) L.im) : L.re < (exp (u L t)).re :=
  hL.re.exp_re (u_mem hL ht) rfl

theorem exp_u_re_le (ht : t ∈ Icc (-L.im) L.im) : L.re ≤ (exp (u L t)).re := by
  rcases ht.1.eq_or_lt with rfl | hl
  · rw [exp_u_left hL]; rfl
  rcases ht.2.eq_or_lt with rfl | hr
  · rw [exp_u_right hL]; rfl
  exact (exp_u_re hL ⟨hl,hr⟩).le

theorem edge_sep₁ (hy : y ∈ Ioo (-L.im) L.im) : exp (u L y) - u L t ≠ 0 :=
  sub_ne_zero.mpr (fun he => (exp_u_re hL hy).ne' ((congrArg re he).trans (u_re L t)))

theorem edge_sep₂ (hy : y ∈ Ioo (-L.im) L.im) : exp (u L t) - u L y ≠ 0 := by
  intro e
  have hn := congrArg norm (sub_eq_zero.mp e)
  exact (u_mem hL hy).2.ne (by simpa only [norm_exp, u_re] using hn.symm)

theorem diff_height (ht : t ∈ Icc (-L.im) L.im) (hy : y ∈ Icc (-L.im) L.im) :
    |(u L t - u L y).im| < 2 * Real.pi := by
  rw [sub_im, u_im, u_im, abs_lt]
  constructor <;> linarith [hL.lt_pi, ht.1, ht.2, hy.1, hy.2]

theorem K_joint (ht : t ∈ Icc (-L.im) L.im) (hy : y ∈ Ioo (-L.im) L.im) :
    AnalyticAt ℂ (fun p : ℂ × ℂ => K p.2 p.1) (u L y, u L t) := by
  have H := (H_an (diff_height hL ht ⟨hy.1.le,hy.2.le⟩)).comp
    (f := fun p : ℂ × ℂ => p.2 - p.1) (x := (u L y,u L t))
    (analyticAt_snd.sub analyticAt_fst)
  exact (H.neg.add ((analyticAt_fst.cexp'.sub analyticAt_snd).inv (edge_sep₁ hL hy))).add
    (analyticAt_snd.cexp'.div (analyticAt_snd.cexp'.sub analyticAt_fst) (edge_sep₂ hL hy))

theorem K_cont (hy : y ∈ Ioo (-L.im) L.im) :
    ContinuousOn (fun t => K (u L t) (u L y)) (Icc (-L.im) L.im) :=
  fun t ht => ((K_joint hL ht hy).continuousAt.comp (f := fun v : ℝ => (u L y,u L v)) (x:=t)
    (continuousAt_const.prodMk (u_cont L).continuousAt)).continuousWithinAt

theorem op_an {g : ℂ → ℂ} (hg : ContinuousOn (fun t => g (u L t)) (Icc (-L.im) L.im))
    (hy : y ∈ Ioo (-L.im) L.im) : AnalyticAt ℂ (op L g) (u L y) :=
  avg_an (Q:=fun p : ℂ × ℂ => K p.2 p.1) (w:=u L y) hL hg (fun _ ht => K_joint hL ht hy)


end Short.Kneser.Seam
