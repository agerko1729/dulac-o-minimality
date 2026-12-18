import Short.SeamMass

noncomputable section
namespace Short.Kneser.Seam
open Complex Set Filter MeasureTheory
open scoped Topology Interval
set_option autoImplicit false


variable {L : ℂ} {y : ℝ}

theorem avg_re {f : ℝ → ℂ} (hi : IntervalIntegrable f volume (-L.im) L.im) :
    (avg L f).re = (2*Real.pi)⁻¹ * ∫ t in -L.im..L.im, (f t).re := by
  have he : (∫ t in -L.im..L.im, (f t).re) = (∫ t in -L.im..L.im, f t).re :=
    Complex.reCLM.intervalIntegral_comp_comm hi
  rw [avg, ← ofReal_inv, re_ofReal_mul,he]

theorem H_cont (pt : IsUpperFixed L) (hy : y ∈ Icc (-L.im) L.im) :
    ContinuousOn (fun t => Seed.H (u L t - u L y)) (Icc (-L.im) L.im) :=
  fun t ht => ((H_an (diff_height pt ht hy)).continuousAt.comp
    (f:=fun t => u L t-u L y) (x:=t) ((u_cont L).sub continuous_const).continuousAt).continuousWithinAt

theorem mass_eq (pt : IsUpperFixed L) (hy : y ∈ Ioo (-L.im) L.im) :
    avg L (fun t ↦ K (u L t) (u L y)) = mass L y := by
  have h (z w : ℂ) : K z w = terms z w - Seed.H (z-w) := by unfold K terms; ring
  have hi : IntervalIntegrable (fun t ↦ Seed.H (u L t - u L y)) volume (-L.im) L.im :=
    (H_cont pt ⟨hy.1.le,hy.2.le⟩).intervalIntegrable_of_Icc (edge_le pt)
  unfold avg
  simp_rw [h]
  rw [intervalIntegral.integral_sub ((terms_cont pt hy).intervalIntegrable _ _) hi,
    terms_integral pt hy,mul_sub]
  rfl

theorem mass_re (pt : IsUpperFixed L) (hy : y ∈ Icc (-L.im) L.im) :
    (mass L y).re = 1 - L.im / Real.pi := by
  have hi : IntervalIntegrable (fun t ↦ Seed.H (u L t - u L y)) volume (-L.im) L.im :=
    (H_cont pt hy).intervalIntegrable_of_Icc (edge_le pt)
  have he : (∫ t in -L.im..L.im, (Seed.H (u L t - u L y)).re) =
      ∫ _ in -L.im..L.im, (1/2 : ℝ) :=
    intervalIntegral.integral_congr (fun t ht => (H_chord pt
      ((uIcc_of_le (edge_le pt)) ▸ ht) hy).1)
  rw [mass, sub_re,reg,avg_re hi,he,intervalIntegral.integral_const,smul_eq_mul,
    ← ofReal_inv,re_ofReal_mul,mul_re,neg_re,neg_im,I_re,I_im,sub_im]
  dsimp only [endval]
  field_simp
  ring

def rate (L : ℂ) : ℝ := (5/3)*(1 - L.im/Real.pi)

theorem rate_pos (pt : IsUpperFixed L) : 0 < rate L := by
  apply mul_pos (by norm_num)
  exact sub_pos.mpr ((div_lt_one Real.pi_pos).mpr pt.lt_pi)

theorem rate_lt_one (pt : IsUpperFixed L) : rate L < 1 := by
  have hl : 2/5 < L.im / Real.pi := (lt_div_iff₀ Real.pi_pos).mpr (by
    linarith [two_fifths_pi_lt pt])
  unfold rate
  linarith

theorem avg_le (pt : IsUpperFixed L) (hy : y ∈ Ioo (-L.im) L.im)
    {f : ℝ → ℂ} {A B : ℝ}
    (hf : ∀ t ∈ Icc (-L.im) L.im, ‖f t‖ ≤ A + B * (K (u L t) (u L y)).re) :
    ‖avg L f‖ ≤ A * (L.im/Real.pi) + B * (1-L.im/Real.pi) := by
  let k := fun t ↦ K (u L t) (u L y)
  have hk : ContinuousOn k (Icc (-L.im) L.im) := K_cont pt hy
  have hi : IntervalIntegrable (fun t => B * (k t).re) volume (-L.im) L.im :=
    (continuousOn_const.mul (continuous_re.comp_continuousOn hk)).intervalIntegrable_of_Icc (edge_le pt)
  have h := intervalIntegral.norm_integral_le_of_norm_le (edge_le pt) (f:=f)
    (g:=fun t => A + B * (k t).re) (Eventually.of_forall (fun t ht => hf t ⟨ht.1.le,ht.2⟩))
    (intervalIntegrable_const.add hi)
  rw [intervalIntegral.integral_add intervalIntegrable_const hi,
    intervalIntegral.integral_const,smul_eq_mul,intervalIntegral.integral_const_mul] at h
  have he : (2*Real.pi)⁻¹ * (∫ t in -L.im..L.im, (k t).re) = 1-L.im/Real.pi := by
    rw [← avg_re (hk.intervalIntegrable_of_Icc (edge_le pt)),mass_eq pt hy,
      mass_re pt ⟨hy.1.le,hy.2.le⟩]
  rw [avg, norm_mul,norm_inv,norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
  apply (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq
  rw [← he]
  field_simp
  ring

theorem op_le (pt : IsUpperFixed L) (hy : y ∈ Ioo (-L.im) L.im)
    {g : ℂ → ℂ} {M : ℝ} (hg : ∀ t ∈ Icc (-L.im) L.im, ‖g (u L t)‖ ≤ M) :
    ‖op L g (u L y)‖ ≤ rate L * M := by
  have h := avg_le (f:=fun t => g (u L t) * K (u L t) (u L y)) (A:=0) (B:=M*(5/3))
    pt hy (by
      intro t ht
      rw [norm_mul,zero_add,mul_assoc]
      exact mul_le_mul (hg t ht) (K_bound pt hy ht)
        (norm_nonneg _) ((norm_nonneg _).trans (hg t ht)))
  apply h.trans_eq
  unfold rate
  ring


end Short.Kneser.Seam
