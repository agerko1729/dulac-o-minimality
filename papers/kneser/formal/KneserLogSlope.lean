import KneserUpper
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Logarithmic displacement

Each divided difference of the principal logarithm on the upper half-plane
has strictly negative imaginary part. Its principal argument therefore gives
a strictly clockwise turn with no ambiguity of branch.
-/

noncomputable section
open Set Complex Filter
open scoped Topology
namespace Short.Kneser.History
set_option autoImplicit false

variable {z w : ℂ}

lemma upper_slit (h : z ∈ upper) : z ∈ slitPlane :=
  mem_slitPlane_iff.mpr (.inr (ne_of_gt (show 0 < z.im from h)))

lemma upper_ne (h : z ∈ upper) : z ≠ 0 := by
  rintro rfl
  simp [upper] at h

lemma log_upper : MapsTo log upper upper := by
  intro z hz
  change 0 < (log z).im
  rw [log_im]
  exact lt_of_le_of_ne (arg_nonneg_iff.mpr (show 0 < z.im from hz).le)
    (fun e => (show 0 < z.im from hz).ne' (arg_eq_zero_iff.mp e.symm).2)

lemma log_analytic : AnalyticOnNhd ℂ log upper := by
  apply DifferentiableOn.analyticOnNhd _ open_upper
  exact fun _ h => (hasDerivAt_log (upper_slit h)).differentiableAt.differentiableWithinAt

lemma slope_analytic (hw : w ∈ upper) : AnalyticOnNhd ℂ (dslope log w) upper :=
  ((differentiableOn_dslope (open_upper.mem_nhds hw)).mpr log_analytic.differentiableOn).analyticOnNhd
    open_upper

private lemma inv_neg (h : z ∈ upper) : z⁻¹.im < 0 := by
  rw [inv_im]
  exact div_neg_of_neg_of_pos (neg_neg_of_pos h) (normSq_pos.mpr (upper_ne h))

lemma slope_negative (hw : w ∈ upper) (hz : z ∈ upper) : (dslope log w z).im < 0 := by
  rcases eq_or_ne z w with rfl | h
  · rw [dslope_same,(hasDerivAt_log (upper_slit hz)).deriv]
    exact inv_neg hz
  let d := z-w
  have hd : d ≠ 0 := sub_ne_zero.mpr h
  let p (t : ℂ) := w + t*d
  let f (t : ℝ) := (log (p t) / d).im
  have hp (t : ℝ) (ht : t ∈ Icc 0 1) : p t ∈ upper := by
    change 0 < (w + (t:ℂ)*(z-w)).im
    simp only [add_im,mul_im,ofReal_re,ofReal_im,sub_im,zero_mul,add_zero]
    change 0 < w.im at hw
    change 0 < z.im at hz
    rcases eq_or_lt_of_le ht.1 with rfl | hpos
    · simpa
    nlinarith [mul_pos hpos hz,mul_nonneg (sub_nonneg.mpr ht.2) hw.le]
  have hD (t : ℝ) (ht : t ∈ Icc 0 1) : HasDerivAt f (p t)⁻¹.im t := by
    have h₁ : HasDerivAt p d (t:ℂ) := by
      simpa only [one_mul] using ((hasDerivAt_id' (t:ℂ)).mul_const d).const_add w
    have h₂ : HasDerivAt (fun u => log (p u) / d) (p t)⁻¹ (t:ℂ) := by
      simpa [hd] using ((hasDerivAt_log (upper_slit (hp t ht))).comp _ h₁).div_const d
    exact imCLM.hasFDerivAt.comp_hasDerivAt t h₂.comp_ofReal
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope f (fun t => (p t)⁻¹.im) zero_lt_one
    (fun t ht => (hD t ht).continuousAt.continuousWithinAt) (fun t ht => hD t (Ioo_subset_Icc_self ht))
  have he' := inv_neg (hp t (Ioo_subset_Icc_self ht))
  rw [he] at he'
  rw [dslope_of_ne _ h,slope_def_field,sub_div,sub_im]
  simpa [f,p,d] using he'

lemma slope_slit (hw : w ∈ upper) (hz : z ∈ upper) : dslope log w z ∈ slitPlane :=
  mem_slitPlane_iff.mpr (.inr (slope_negative hw hz).ne)

def turn (L z : ℂ) := L + log (dslope log L z)

lemma turn_analytic (hw : w ∈ upper) : AnalyticOnNhd ℂ (turn w) upper := by
  apply DifferentiableOn.analyticOnNhd _ open_upper
  intro z hz
  exact (((hasDerivAt_log (slope_slit hw hz)).differentiableAt.comp z
    (slope_analytic hw z hz).differentiableAt).const_add w).differentiableWithinAt

lemma turn_zero (hw : w ∈ upper) (h : log w = w) : turn w w = 0 := by
  rw [turn,dslope_same,(hasDerivAt_log (upper_slit hw)).deriv,log_inv,h,add_neg_cancel]
  intro e
  exact (show 0 < w.im from hw).ne' (arg_eq_pi_iff.mp e).2

end Short.Kneser.History
