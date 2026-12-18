import Short.SeamGeometry

noncomputable section
namespace Short.Kneser.Seam
open Complex Set Filter MeasureTheory
open scoped Topology Interval
set_option autoImplicit false

variable {L : ℂ} {t y : ℝ}

theorem kernel_off_end (pt : IsUpperFixed L) (ht : t ∈ Icc (-L.im) L.im)
    (hy : y ∈ Icc (-L.im) L.im) (hf : exp (u L y) = u L y) (hn : t ≠ y) :
    ContinuousAt (fun p : ℝ × ℝ => K (u L p.2) (u L p.1)) (y,t) ∧
    K (u L t) (u L y) = 0 := by
  have hne : u L t ≠ u L y := fun he => hn (congrArg im he)
  have hne' : exp (u L t) ≠ exp (u L y) := fun he => hne
    (exp_inj_of_neg_pi_lt_of_le_pi (by simp; linarith [pt.lt_pi,ht.1])
      (by simp; linarith [pt.lt_pi,ht.2]) (by simp; linarith [pt.lt_pi,hy.1])
      (by simp; linarith [pt.lt_pi,hy.2]) he)
  constructor
  · have h₁ : exp (u L y) - u L t ≠ 0 := by rw [hf]; exact sub_ne_zero.mpr hne.symm
    have h₂ : exp (u L t) - u L y ≠ 0 := by rw [← hf]; exact sub_ne_zero.mpr hne'
    have hk : AnalyticAt ℂ (fun p : ℂ × ℂ => K p.2 p.1) (u L y,u L t) := by
      have H := (H_an (diff_height pt ht hy)).comp
        (f := fun p : ℂ × ℂ => p.2 - p.1) (x := (u L y,u L t))
        (analyticAt_snd.sub analyticAt_fst)
      exact (H.neg.add ((analyticAt_fst.cexp'.sub analyticAt_snd).inv h₁)).add
        (analyticAt_snd.cexp'.div (analyticAt_snd.cexp'.sub analyticAt_fst) h₂)
    exact hk.continuousAt.comp (f := fun p : ℝ × ℝ => (u L p.1,u L p.2)) (x:=(y,t))
      (((u_cont L).comp continuous_fst).prodMk ((u_cont L).comp continuous_snd)).continuousAt
  · rw [K,H_eq' hne',hf,show u L y-u L t = -(u L t-u L y) by ring, inv_neg]
    ring

theorem fixed_of_end (pt : IsUpperFixed L) (hy : y ∈ Icc (-L.im) L.im)
    (he : y ∉ Ioo (-L.im) L.im) : exp (u L y) = u L y := by
  rcases hy.1.eq_or_lt with rfl | hl
  · exact exp_u_left pt
  rcases hy.2.eq_or_lt with rfl | hu
  · exact exp_u_right pt
  exact (he ⟨hl,hu⟩).elim

theorem op_sub (pt : IsUpperFixed L) (hy : y ∈ Ioo (-L.im) L.im) {g f : ℂ → ℂ}
    (hg : ContinuousOn (fun t => g (u L t)) (Icc (-L.im) L.im))
    (hf : ContinuousOn (fun t => f (u L t)) (Icc (-L.im) L.im)) :
    op L (g-f) (u L y) = op L g (u L y) - op L f (u L y) := by
  have i (v : ℂ → ℂ) (hv : ContinuousOn (fun t => v (u L t)) (Icc (-L.im) L.im)) :
      IntervalIntegrable (fun t => v (u L t) * K (u L t) (u L y)) volume (-L.im) L.im :=
    (hv.mul (K_cont pt hy)).intervalIntegrable_of_Icc (edge_le pt)
  unfold op avg
  simp only [Pi.sub_apply,sub_mul]
  rw [intervalIntegral.integral_sub (i g hg) (i f hf),mul_sub]


end Short.Kneser.Seam
