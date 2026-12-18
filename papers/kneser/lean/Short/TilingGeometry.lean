import Short.KneserGeometry
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Calculus.DSlope
open Set Filter
open scoped Topology
open Complex

/-! Geometry at the upper vertex of the initial region. -/
noncomputable section
namespace Short.Kneser

variable {L : ℂ}

theorem IsUpperFixed.log_fixed_end (h : IsUpperFixed L) : log L = L := by
  calc
    log L = log (exp L) := congrArg log h.fixed.symm
    _ = L := log_exp (by linarith [Real.pi_pos,h.pos]) h.lt_pi.le

/-- The closed wedge of tangent directions at the upper vertex, omitting zero. -/
def endRays (L : ℂ) : Set ℂ :=
  {w | 0 ≤ w.re ∧ w.im < 0 ∧ w.re * L.re + w.im * L.im ≤ 0}

theorem endRays_connected (L : ℂ) : IsPreconnected (endRays L) := by
  apply Convex.isPreconnected
  intro v hv w hw a b ha hb hab
  change 0 ≤ (a • v + b • w).re ∧ _
  simp only [add_re, smul_re, add_im, smul_im, smul_eq_mul]
  refine ⟨add_nonneg (mul_nonneg ha hv.1) (mul_nonneg hb hw.1), ?_, ?_⟩
  · rcases ha.eq_or_lt with he | hp
    · have ha' : a = 0 := he.symm
      subst a
      have hb' : b = 1 := by linarith
      simpa [hb'] using hw.2.1
    · exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg hp hv.2.1)
        (mul_nonpos_of_nonneg_of_nonpos hb hw.2.1.le)
  · nlinarith only [mul_nonpos_of_nonneg_of_nonpos ha hv.2.2,
        mul_nonpos_of_nonneg_of_nonpos hb hw.2.2]

theorem IsUpperFixed.ray_of_re (h : IsUpperFixed L) {w : ℂ} (hne : w ≠ 0)
    (hr : 0 ≤ w.re) (hd : w.re * L.re + w.im * L.im ≤ 0) : w ∈ endRays L := by
  refine ⟨hr, ?_, hd⟩
  by_contra! hi
  have hr' : w.re = 0 := by
    by_contra! hz
    have hp := mul_pos (lt_of_le_of_ne hr (Ne.symm hz)) h.re.pos
    linarith [mul_nonneg hi h.pos.le]
  have hi' : w.im = 0 := by
    by_contra! hz
    have hp := mul_pos (lt_of_le_of_ne hi (Ne.symm hz)) h.pos
    linarith [mul_nonneg hr h.re.pos.le]
  exact hne (Complex.ext hr' hi')

theorem IsUpperFixed.rays_of_initial (h : IsUpperFixed L)
    {z : ℂ} (hz : z ∈ initialRegion L) : z - L ∈ endRays L := by
  apply h.ray_of_re (sub_ne_zero.mpr hz.2.2.1) (by simpa using hz.1)
  have hn := pow_le_pow_left₀ (norm_nonneg z) hz.2.1 2
  simp only [Complex.sq_norm, normSq_apply] at hn
  simp only [sub_re, sub_im]
  nlinarith only [hn, sq_nonneg (z.re-L.re),sq_nonneg (z.im-L.im)]

theorem endRays_smul {w : ℂ} (hw : w ∈ endRays L) {c : ℝ} (hc : 0 < c) :
    c • w ∈ endRays L := by
  change 0 ≤ (c • w).re ∧ _
  simp only [smul_re,smul_im, smul_eq_mul]
  refine ⟨mul_nonneg hc.le hw.1, mul_neg_of_pos_of_neg hc hw.2.1, ?_⟩
  nlinarith only [mul_nonpos_of_nonneg_of_nonpos hc.le hw.2.2]

theorem IsUpperFixed.ray_left (h : IsUpperFixed L) : -I ∈ endRays L := by
  simp [endRays, h.pos.le]

theorem IsUpperFixed.ray_right (h : IsUpperFixed L) : -I * L ∈ endRays L := by
  simp [endRays, mul_re, mul_im,h.pos.le,h.re.pos,mul_comm]


theorem IsUpperFixed.ray_signs (h : IsUpperFixed L) {w : ℂ} (hw : w ∈ endRays L) :
    0 < (w * L).re ∧ (w / L / L).re < 0 ∧ (0 < w.re ∨ (w/L).re < 0) := by
  have hq : 0 < normSq L := normSq_pos.mpr (by
    rintro rfl
    simpa using h.pos)
  have hr : (w/L).re ≤ 0 := by
    rw [div_re,← add_div]
    exact div_nonpos_of_nonpos_of_nonneg hw.2.2 hq.le
  have hi : (w/L).im < 0 := by
    rw [div_im,← sub_div]
    exact div_neg_of_neg_of_pos (sub_neg.mpr
      ((mul_neg_of_neg_of_pos hw.2.1 h.re.pos).trans_le (mul_nonneg hw.1 h.pos.le))) hq
  refine ⟨?_,?_,?_⟩
  · rw [mul_re]
    exact sub_pos.mpr ((mul_neg_of_neg_of_pos hw.2.1 h.pos).trans_le (mul_nonneg hw.1 h.re.pos.le))
  · rw [div_re,← add_div]
    exact div_neg_of_neg_of_pos (add_neg_of_nonpos_of_neg
      (mul_nonpos_of_nonpos_of_nonneg hr h.re.pos.le) (mul_neg_of_neg_of_pos hi h.pos)) hq
  · rcases hw.1.eq_or_lt with he | hp
    · right
      rw [div_re,← he,zero_mul,zero_div,zero_add]
      exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hw.2.1 h.pos) hq
    · exact Or.inl hp


/-- Points at which the two extensions across the edges can be used. -/
def endCollar (L : ℂ) : Set ℂ :=
  {z | 0 < z.re ∧ L.re < (exp z).re ∧ ‖log z‖ < ‖L‖ ∧ (L.re < z.re ∨ ‖z‖ < ‖L‖)}

theorem end_nonzero {z : ℂ} (hr : 0 < z.re) : z ≠ 0 := by
  rintro rfl
  simp at hr

theorem end_log_diff {z : ℂ} (hr : 0 < z.re) : HasDerivAt log z⁻¹ z :=
  hasDerivAt_log (mem_slitPlane_iff.mpr (Or.inl hr))

theorem IsUpperFixed.log_re_lt_end (h : IsUpperFixed L) {z : ℂ} (hr : 0 < z.re) :
    (log z).re < L.re ↔ ‖z‖ < ‖L‖ := by
  rw [log_re,h.radius,Real.log_lt_iff_lt_exp (norm_pos_iff.mpr (end_nonzero hr))]

private theorem slope_near {g : ℂ → ℂ} {g' : ℂ} (hg : HasDerivAt g g' L) (w : ℂ) :
    Tendsto (fun p : ℂ × ℂ => (p.2 * dslope g L p.1).re) (𝓝 (L,w)) (𝓝 (w*g').re) := by
  have hd := continuousAt_dslope_same.mpr hg.differentiableAt
  have hc : ContinuousAt (fun p : ℂ × ℂ => (p.2 * dslope g L p.1).re) (L,w) :=
    continuous_re.continuousAt.comp
      (continuousAt_snd.mul (hd.comp continuousAt_fst))
  simpa only [dslope_same,hg.deriv] using hc.tendsto

private theorem slope_eq (g : ℂ → ℂ) {z w : ℂ} {r : ℝ} (he : z = L + r • w) :
    (g z).re - (g L).re = r * (w * dslope g L z).re := by
  have hs := sub_smul_dslope g L z
  rw [show z - L = r • w by rw [he,add_sub_cancel_left], smul_assoc] at hs
  simpa only [sub_re, smul_re,smul_eq_mul] using congrArg Complex.re hs.symm

theorem IsUpperFixed.collar_near_ray (h : IsUpperFixed L) {w : ℂ} (hw : w ∈ endRays L) :
    ∀ᶠ p : ℂ × ℂ in 𝓝 (L,w), ∀ r : ℝ, 0 < r → p.1 = L + r • p.2 → p.1 ∈ endCollar L := by
  obtain ⟨h₁,h₂,h₃⟩ := h.ray_signs hw
  have he : HasDerivAt exp L L := by simpa only [h.fixed] using hasDerivAt_exp L
  have hl := end_log_diff h.re.pos
  have hll : HasDerivAt (log ∘ log) (L⁻¹ * L⁻¹) L := by
    have hl' : HasDerivAt log L⁻¹ (log L) := by rw [h.log_fixed_end]; exact hl
    exact hl'.comp L hl
  have hep := (slope_near he w).eventually (Ioi_mem_nhds h₁)
  rw [div_eq_mul_inv,div_eq_mul_inv,mul_assoc] at h₂
  have hlp := (slope_near hll w).eventually (Iio_mem_nhds h₂)
  have hp : ∀ᶠ p : ℂ × ℂ in 𝓝 (L,w), 0 < p.1.re ∧ 0 < (log p.1).re := by
    have ha : Tendsto (fun p : ℂ × ℂ => p.1.re) (𝓝 (L,w)) (𝓝 L.re) :=
      (continuous_re.comp continuous_fst).continuousAt
    have hb : Tendsto (fun p : ℂ × ℂ => (log p.1).re) (𝓝 (L,w)) (𝓝 (log L).re) :=
      (continuous_re.continuousAt.comp hl.continuousAt).tendsto.comp
        (show Tendsto Prod.fst (𝓝 (L,w)) (𝓝 L) from continuousAt_fst)
    rw [h.log_fixed_end] at hb
    exact (ha.eventually (Ioi_mem_nhds h.re.pos)).and (hb.eventually (Ioi_mem_nhds h.re.pos))
  have hq : ∀ᶠ p : ℂ × ℂ in 𝓝 (L,w), 0 < p.2.re ∨ (p.2 * dslope log L p.1).re < 0 := by
    rcases h₃ with h₃|h₃
    · have hh : Tendsto (fun p : ℂ × ℂ => p.2.re) (𝓝 (L,w)) (𝓝 w.re) :=
        (continuous_re.comp continuous_snd).continuousAt
      exact (hh.eventually (Ioi_mem_nhds h₃)).mono fun _ hv => Or.inl hv
    · rw [div_eq_mul_inv] at h₃
      exact ((slope_near hl w).eventually (Iio_mem_nhds h₃)).mono fun _ hv => Or.inr hv
  filter_upwards [hep,hlp,hp,hq] with p h₁ h₂ hp hq r hr heq
  refine ⟨hp.1,?_,?_,?_⟩
  · have hs := slope_eq exp heq
    rw [h.fixed] at hs
    exact sub_pos.mp (hs.symm ▸ mul_pos hr h₁)
  · apply (h.log_re_lt_end hp.2).mp
    have hs := slope_eq (log ∘ log) heq
    simp only [Function.comp_apply,h.log_fixed_end] at hs
    exact sub_neg.mp (hs.symm ▸ mul_neg_of_pos_of_neg hr h₂)
  · rcases hq with hq|hq
    · left
      rw [heq,add_re,smul_re,smul_eq_mul]
      exact lt_add_of_pos_right _ (mul_pos hr hq)
    · right
      apply (h.log_re_lt_end hp.1).mp
      have hs := slope_eq log heq
      rw [h.log_fixed_end] at hs
      exact sub_neg.mp (hs.symm ▸ mul_neg_of_pos_of_neg hr hq)

end Short.Kneser
