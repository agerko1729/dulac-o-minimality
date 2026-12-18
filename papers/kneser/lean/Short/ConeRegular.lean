import Short.ConeDist

/-! Bounds for the regularized Cauchy kernel on a vertical segment. -/
noncomputable section
namespace Short.Kneser.Seam
open Set Real Filter
open scoped Topology
variable {L : ℂ}

private def imagDefect (x : ℝ) := 1/(2*x) - cos x/(2*sin x)

private theorem imag_pos (pt : IsUpperFixed L) {x : ℝ} (hx : x ∈ Ioc 0 L.im) :
    0 ≤ imagDefect x ∧ imagDefect x ≤ 0.26 := by
  have hxs : 0 < sin x := sin_pos_of_pos_of_lt_pi hx.1 (hx.2.trans_lt pt.lt_pi)
  have hx' := hx.2.trans_lt (im_bounds pt).2
  have hxc : 0 < cos x := cos_pos_of_mem_Ioo ⟨by linarith [hx.1,pi_pos],hx'⟩
  have hh := lt_tan hx.1 hx'
  rw [tan_eq_sin_div_cos,lt_div_iff₀ hxc] at hh
  have hdef : 2 * x * sin x * imagDefect x = sin x - x * cos x := by
    unfold imagDefect
    field_simp [hx.1.ne',hxs.ne']
  have hpos : 0 < 2*x*sin x := mul_pos (mul_pos (by norm_num) hx.1) hxs
  constructor
  · exact nonneg_of_mul_nonneg_right (by rw [hdef]; linarith) hpos
  have hs := mul_le_mul_of_nonneg_left
    (sin_chord pt.pos pt.lt_pi (show L.im-x ∈ Icc 0 L.im from
      ⟨sub_nonneg.mpr hx.2, sub_le_self _ hx.1.le⟩)) (norm_nonneg L)
  rw [mul_left_comm ‖L‖ (L.im-x),sin_endpoint pt,mul_comm (L.im-x),
    mul_left_comm ‖L‖ L.im] at hs
  have hv := (mul_le_mul_iff_of_pos_left pt.pos).mp hs
  rw [sin_sub,mul_sub,← mul_assoc,← mul_assoc,sin_endpoint pt,cos_endpoint pt] at hv
  have hu : sin x * (L.im-x) ≤ x * (L.im * cos x - L.re * sin x) :=
    (mul_le_mul_of_nonneg_right (sin_le hx.1.le) (sub_nonneg.mpr hx.2)).trans
      (mul_le_mul_of_nonneg_left hv hx.1.le)
  have hp : 1-L.re ≤ 0.52*L.im := by linarith only [(re_bounds pt).1,(im_bounds pt).1]
  apply (mul_le_mul_iff_of_pos_left hpos).mp
  rw [hdef]
  apply (mul_le_mul_iff_of_pos_left pt.pos).mp
  nlinarith only [hu,mul_le_mul_of_nonneg_right hp (mul_nonneg hx.1.le hxs.le)]

private theorem H_vertical {x : ℝ} (hx : x ≠ 0) (hs : sin x ≠ 0) :
    Seed.H (⟨0,2*x⟩:ℂ) = ⟨1/2,imagDefect x⟩ := by
  let z : ℂ := ⟨0,x⟩
  have he : Complex.exp z = ⟨cos x,sin x⟩ := by
    apply Complex.ext <;> simp [Complex.exp_re,Complex.exp_im,z]
  have he' : Complex.exp (-z) = ⟨cos x,-sin x⟩ := by
    apply Complex.ext <;> simp [Complex.exp_re,Complex.exp_im,z]
  have hne : Complex.exp z ≠ Complex.exp (-z) := by
    rw [he,he']
    intro hc
    have hc' : sin x = -sin x := congrArg Complex.im hc
    exact hs (by linarith)
  have hd : z-(-z) = ⟨0,2*x⟩ := by
    apply Complex.ext <;> simp [z,two_mul]
  have hdiff : Complex.exp z - Complex.exp (-z) = ⟨0,2*sin x⟩ := by
    rw [he,he']
    apply Complex.ext <;> simp [two_mul]
  rw [←hd,H_eq' hne,hd,hdiff,he]
  apply Complex.ext
  · simp only [Complex.sub_re,Complex.div_re,Complex.inv_re,Complex.normSq_apply,
      mul_zero,zero_div,zero_add,sub_zero]
    field_simp
  · simp only [imagDefect,Complex.sub_im,Complex.div_im,Complex.inv_im,Complex.normSq_apply,
      mul_zero,zero_div,zero_add]
    field_simp
    ring

private theorem H_positive (pt : IsUpperFixed L) {x : ℝ} (hx : x ∈ Ioc 0 L.im) :
    (Seed.H (⟨0,2*x⟩:ℂ)).re = 1/2 ∧ |(Seed.H (⟨0,2*x⟩:ℂ)).im| ≤ 0.26 := by
  rw [H_vertical hx.1.ne' (sin_pos_of_pos_of_lt_pi hx.1 (hx.2.trans_lt pt.lt_pi)).ne']
  change _ ∧ |imagDefect x| ≤ _
  rw [abs_of_nonneg (imag_pos pt hx).1]
  exact ⟨rfl,(imag_pos pt hx).2⟩

private theorem H_bounds (pt : IsUpperFixed L) {x : ℝ} (hx : x ∈ Icc (-L.im) L.im) :
    (Seed.H (⟨0,2*x⟩:ℂ)).re = 1/2 ∧ |(Seed.H (⟨0,2*x⟩:ℂ)).im| ≤ 0.26 := by
  rcases lt_trichotomy x 0 with hn|rfl|hp
  · have hs : sin x ≠ 0 := by
      have hh := sin_pos_of_pos_of_lt_pi (neg_pos.mpr hn)
        (lt_of_le_of_lt (by linarith [hx.1] : -x ≤ L.im) pt.lt_pi)
      rw [sin_neg] at hh
      linarith
    have hneg : imagDefect x = -(imagDefect (-x)) := by
      simp [imagDefect,div_neg_eq_neg_div]
      ring
    rw [H_vertical hn.ne hs]
    change _ ∧ |imagDefect x| ≤ _
    obtain ⟨ha,hb⟩ := imag_pos pt (show -x ∈ Ioc 0 L.im by constructor <;> linarith [hx.1])
    rw [hneg,abs_neg,abs_of_nonneg ha]
    exact ⟨rfl,hb⟩
  · let f := fun x : ℝ => (⟨0,2*x⟩:ℂ)
    have hf : Continuous f := by
      have hh : f = fun x : ℝ => (↑(2*x) : ℂ) * Complex.I := by
        funext x
        apply Complex.ext <;> simp [f]
      rw [hh]
      fun_prop
    have hc := (H_an (v:=f 0) (by simpa [f] using pi_pos)).continuousAt.comp hf.continuousAt
    have he : ∀ᶠ x : ℝ in 𝓝[>] 0, (Seed.H (f x)).re = 1/2 ∧ |(Seed.H (f x)).im| ≤ 0.26 := by
      filter_upwards [Ioc_mem_nhdsGT pt.pos] with x hx
      exact H_positive pt hx
    have hr := (Complex.continuous_re.continuousAt.comp hc).tendsto.mono_left
      (nhdsWithin_le_nhds (s:=Ioi 0))
    have hi := (Complex.continuous_im.continuousAt.comp hc).abs.tendsto.mono_left
      (nhdsWithin_le_nhds (s:=Ioi 0))
    exact ⟨tendsto_nhds_unique (hr.congr' (he.mono fun _ h => h.1)) tendsto_const_nhds,
      le_of_tendsto hi (he.mono fun _ h => h.2)⟩
  · exact H_positive pt ⟨hp,hx.2⟩

theorem H_chord (pt : IsUpperFixed L) {t y : ℝ}
    (ht : t ∈ Icc (-L.im) L.im) (hy : y ∈ Icc (-L.im) L.im) :
    (Seed.H (u L t-u L y)).re = 1/2 ∧ |(Seed.H (u L t-u L y)).im| ≤ 0.26 := by
  have he : u L t-u L y = ⟨0,2*((t-y)/2)⟩ := by
    apply Complex.ext <;> simp
    ring
  rw [he]
  apply H_bounds pt
  constructor <;> linarith [ht.1,ht.2,hy.1,hy.2]

end Short.Kneser.Seam
