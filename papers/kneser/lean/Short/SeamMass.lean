import Short.SeamChord
import Short.SeamJump
import Short.ConeKernel

noncomputable section
namespace Short.Kneser.Seam
open Complex Set Filter MeasureTheory
open scoped Topology Interval
set_option autoImplicit false

variable {L : ℂ} {y : ℝ}

def terms (z w : ℂ) := (exp w - z)⁻¹ + exp z / (exp z - w)
def reg (L : ℂ) (y : ℝ) := avg L (fun t ↦ Seed.H (u L t - u L y))

/-- The continuation to the closed interval of the integral of the seam kernel. -/
def mass (L : ℂ) (y : ℝ) : ℂ :=
  (↑(2*Real.pi) : ℂ)⁻¹ * (-I * (endval L L.im y Real.pi -
    endval L (-L.im) y (-Real.pi))) - reg L y

theorem reg_cont (pt : IsUpperFixed L) : ContinuousOn (reg L) (Icc (-L.im) L.im) := by
  intro y hy
  have ha : AnalyticAt ℂ (fun w ↦ avg L (fun t ↦ (1:ℂ) * Seed.H (u L t - w))) (u L y) := by
    apply avg_an (Q:=fun p : ℂ × ℂ ↦ Seed.H (p.2 - p.1)) pt continuousOn_const
    intro t ht
    exact (H_an (diff_height pt ht hy)).comp
      (f := fun p : ℂ × ℂ ↦ p.2 - p.1) (x := (u L y,u L t))
      (analyticAt_snd.sub analyticAt_fst)
  simp only [one_mul] at ha
  exact (ha.continuousAt.comp (f:=u L) (u_cont L).continuousAt).continuousWithinAt

theorem endval_cont (pt : IsUpperFixed L) {t s : ℝ} (ht : t ∈ Icc (-L.im) L.im) :
    ContinuousOn (fun y ↦ endval L t y s) (Icc (-L.im) L.im) := by
  have hc : Continuous (fun y ↦ ‖Seed.S (u L t - u L y)‖) :=
    (Seed.diff_S.continuous.comp (continuous_const.sub (u_cont L))).norm
  have hl := hc.continuousOn.log (fun y hy => norm_ne_zero_iff.mpr
    (S_nonzero (diff_height pt ht hy)))
  have he (y : ℝ) : endval L t y s = ↑(-L.re - Real.log ‖Seed.S (u L t - u L y)‖) +
      ↑(s - (y+t)/2) * I := (re_add_im _).symm
  simp only [he]
  exact (continuous_ofReal.comp_continuousOn (continuousOn_const.sub hl)).add
    ((continuous_ofReal.comp_continuousOn (continuousOn_const.sub
      ((continuousOn_id.add continuousOn_const).div_const 2))).mul continuousOn_const)

theorem mass_cont (pt : IsUpperFixed L) : ContinuousOn (mass L) (Icc (-L.im) L.im) :=
  (continuousOn_const.mul (continuousOn_const.mul
    ((endval_cont pt ⟨edge_le pt,le_rfl⟩).sub (endval_cont pt ⟨le_rfl,edge_le pt⟩)))).sub
      (reg_cont pt)

theorem terms_cont (pt : IsUpperFixed L) (hy : y ∈ Ioo (-L.im) L.im) :
    Continuous (fun t ↦ terms (u L t) (u L y)) := by
  have hc := continuous_exp.comp (u_cont L)
  exact ((continuous_const.sub (u_cont L)).inv₀ (fun _ => edge_sep₁ pt hy)).add
    (hc.div (hc.sub continuous_const) (fun _ => edge_sep₂ pt hy))

theorem terms_integral (pt : IsUpperFixed L) (hy : y ∈ Ioo (-L.im) L.im) :
    (∫ t in -L.im..L.im, terms (u L t) (u L y)) =
      -I * (endval L L.im y Real.pi - endval L (-L.im) y (-Real.pi)) := by
  have hd (t : ℝ) (ht : t ∈ uIcc (-L.im) L.im) :
      HasDerivAt (fun s ↦ -I * prim (u L s) (u L y)) (terms (u L t) (u L y)) t := by
    rw [uIcc_of_le (edge_le pt)] at ht
    have h₁ : exp (u L t) - u L y ∈ slitPlane := by
      rcases (exp_u_re_le pt ht).eq_or_lt with he | he
      · right
        intro hn
        apply edge_sep₂ (t:=t) pt hy
        exact Complex.ext (by simp [← he]) hn
      · left
        simpa only [sub_re,u_re,sub_pos] using he
    have h₂ : exp (u L y) - u L t ∈ slitPlane := by
      left
      simpa only [sub_re,u_re,sub_pos] using exp_u_re pt hy
    have h₃ := (((u_deriv L t).cexp.sub_const (u L y)).clog_real h₁).sub
      (((u_deriv L t).const_sub (exp (u L y))).clog_real h₂)
    convert h₃.const_mul (-I) using 1 <;> try rfl
    unfold terms
    simp only [div_eq_mul_inv]
    linear_combination ((exp (u L y) - u L t)⁻¹ + exp (u L t) * (exp (u L t)-u L y)⁻¹) * I_mul_I
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((terms_cont pt hy).intervalIntegrable _ _),
    prim_right pt hy, prim_left pt hy, mul_sub]


end Short.Kneser.Seam
