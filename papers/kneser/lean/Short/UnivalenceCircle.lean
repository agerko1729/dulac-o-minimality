import Short.UnivalenceGaps
import Mathlib.Analysis.Complex.AbsMax

noncomputable section
namespace Short.Kneser.Seam
open Set Filter Function Complex Metric
open scoped Topology

variable {α : Type*} {l : Filter α} {r : α → ℝ} {v : α → ℂ}
  {w L c : ℂ} {F : ℂ → ℂ}

def rescaled (L : ℂ) (F : ℂ → ℂ) (c : ℂ) (r : ℝ) (v : ℂ) : ℂ :=
  qlog r • endExtension L F (center L r v) - c

theorem EndBound.weight_lim (hb : EndBound L F c) (pt : IsUpperFixed L)
    (hr : Tendsto r l (𝓝[>] 0)) (hv : Tendsto v l (𝓝 w))
    (h1 : dotL L w < 0) (h2 : 0 < (w*L).re) :
    Tendsto (fun n => |(v n).re| • rescaled L F c (r n) (v n)) l (𝓝 0) := by
  have hr' := hb.right_scaled pt hr hv h1
  have hl := hb.left_scaled pt hr hv h2
  have hm : Tendsto (fun n => max 0 (-(v n).re)) l (𝓝 (max 0 (- w.re))) :=
    tendsto_const_nhds.max ((continuous_re.tendsto w).comp hv).neg
  have hd := (gapL_lim pt hr hv).eventually (Ioi_mem_nhds (gapL_pos pt h1))
  have hc := (hr'.add hl).sub (hm.smul ((qlog_zero.comp hr).smul_const (1:ℂ)))
  simp only [zero_add,zero_smul,smul_zero,sub_zero,comp_apply] at hc
  apply hc.congr'
  filter_upwards [hd,hr.eventually eventually_mem_nhdsWithin] with n hd hn
  change 0 < r n at hn
  have h := center_re L (r n) (v n)
  have ht : ‖center L (r n) (v n)‖ < ‖L‖ :=
    sub_pos.mp ((gapL_eq pt _ _).symm ▸ mul_pos hn hd)
  unfold rescaled endExtension
  rcases lt_or_ge (v n).re 0 with hv|hv
  · have h' := sub_neg.mp (h.symm ▸ mul_neg_of_pos_of_neg hn hv)
    rw [ite_eq_left h',max_eq_left hv.le,max_eq_right (neg_nonneg.mpr hv.le),
      abs_of_neg hv,zero_smul,zero_add,smul_sub]
    simp only [smul_sub]
    abel
  · have h' := sub_nonneg.mp (h.symm ▸ mul_nonneg hn.le hv)
    rw [ite_eq_right h'.not_gt,ite_eq_right ht.le.not_gt,max_eq_left (neg_nonpos.mpr hv),
      max_eq_right hv,abs_of_nonneg hv,zero_smul,zero_smul,add_zero,sub_zero]

theorem EndBound.off_left (hb : EndBound L F c) (pt : IsUpperFixed L)
    (hr : Tendsto r l (𝓝[>] 0)) (hv : Tendsto v l (𝓝 w))
    (h1 : dotL L w < 0) (h2 : 0 < (w*L).re) (h3 : w.re ≠ 0) :
    Tendsto (fun n => rescaled L F c (r n) (v n)) l (𝓝 0) := by
  have ht := ((continuous_re.tendsto w).comp hv).abs
  have he := (ht.inv₀ (abs_ne_zero.mpr h3)).smul (hb.weight_lim pt hr hv h1 h2)
  rw [smul_zero] at he
  apply he.congr'
  filter_upwards [ht.eventually (eventually_ne_nhds (abs_ne_zero.mpr h3))] with n hn
  dsimp only [comp_apply] at hn ⊢
  rw [smul_smul,inv_mul_cancel₀ hn,one_smul]

/-- Polynomial weight whose modulus on the circle is proportional
to the distance from the straight edge. -/
def diskWeight (w : ℂ) (R : ℝ) (v : ℂ) := (v - w)^2 + (R : ℂ)^2

theorem norm_diskWeight {w v : ℂ} {R : ℝ} (h : w.re = 0) (hv : v ∈ sphere w R) :
    ‖diskWeight w R v‖ = (2*R)*|v.re| := by
  have hn : ‖v-w‖ = R := by simpa only [mem_sphere,dist_eq_norm] using hv
  have he := congrArg (fun r : ℝ => r^2) hn
  rw [Complex.sq_norm,Complex.normSq_apply,sub_re,sub_im,h,sub_zero] at he
  have hx : diskWeight w R v = (v-w) * (2*v.re : ℝ) := by
    apply Complex.ext
    · simp only [diskWeight,pow_two,add_re,mul_re,sub_re,sub_im,h,ofReal_re,ofReal_im]
      nlinarith only [he]
    · simp only [diskWeight,pow_two,add_im,mul_im,sub_re,sub_im,h,ofReal_re,ofReal_im]
      ring
  rw [hx,norm_mul,hn,norm_real,Real.norm_eq_abs,abs_mul,abs_two]
  ring

theorem EndBound.sphere_bound (hb : EndBound L F c) (pt : IsUpperFixed L)
    {R : ℝ} (hw : w.re = 0)
    (hgood : ∀ v ∈ sphere w R, dotL L v < 0 ∧ 0 < (v*L).re)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ v ∈ sphere w R,
      ‖rescaled L F c r v * diskWeight w R v‖ ≤ ε := by
  by_contra! hn
  obtain ⟨r,hr,ht⟩ := exists_seq_forall_of_frequently hn
  choose v hv hh using ht
  obtain ⟨u,hu,φ,hφ,hlim⟩ := (isCompact_sphere w R).tendsto_subseq hv
  obtain ⟨hu1,hu2⟩ := hgood u hu
  have h := (hb.weight_lim pt (hr.comp hφ.tendsto_atTop) hlim hu1 hu2).norm.const_mul (2*R)
  rw [norm_zero,mul_zero] at h
  obtain ⟨n,hn⟩ := (h.eventually_lt_const he).exists
  have h' := hh (φ n)
  rw [norm_mul,norm_diskWeight hw (hv _)] at h'
  simp only [comp_apply,norm_smul,Real.norm_eq_abs,abs_abs] at hn
  linarith

end Short.Kneser.Seam
