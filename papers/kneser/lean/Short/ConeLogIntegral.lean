import Short.SeamEnd
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Integrating a kernel with a simple pole truncated at a positive radius. -/
noncomputable section
namespace Short.Kneser.Seam
open Set Filter MeasureTheory
open scoped Topology Interval

/-- On the truncated interval the error is bounded by a constant plus
an arbitrarily small multiple of the logarithm. -/
theorem integral_compare {b a s M ε : ℝ} (ha : a ≤ s) (hs : s < b)
    {f : ℝ → ℂ} (hf : ContinuousOn f (Icc a s)) (c : ℂ)
    (h : ∀ t ∈ Icc a s, ‖(b-t) • f t - c‖ ≤ ε + M*(b-t)) :
    ‖(∫ t in a..s, f t) - (Real.log (b-a)-Real.log (b-s)) • c‖ ≤
      ε * (Real.log (b-a)-Real.log (b-s)) + M*(s-a) := by
  let p := fun t : ℝ => (b-t)⁻¹
  have hp (t : ℝ) (ht : t ∈ Icc a s) : 0 < b-t :=
    sub_pos.mpr (ht.2.trans_lt hs)
  have hpc : ContinuousOn p (Icc a s) :=
    (continuous_const.sub continuous_id).continuousOn.inv₀ (fun t ht => (hp t ht).ne')
  have hi : IntervalIntegrable p volume a s := hpc.intervalIntegrable_of_Icc ha
  have hlog : (∫ t in a..s, p t) = Real.log (b-a)-Real.log (b-s) := by
    have hd : ∀ t ∈ uIcc a s, HasDerivAt (fun x => -Real.log (b-x)) (p t) t := by
      rw [uIcc_of_le ha]
      intro t ht
      have hh := ((Real.hasDerivAt_log (hp t ht).ne').comp t
        ((hasDerivAt_id t).const_sub b)).neg
      simp only [mul_neg,mul_one,neg_neg] at hh
      exact hh
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
    ring
  have herr : ∀ t ∈ Icc a s, ‖f t - p t • c‖ ≤ ε * p t + M := by
    intro t ht
    have ht' := hp t ht
    apply (mul_le_mul_iff_of_pos_left ht').mp
    have hh : (b-t) • (f t - p t • c) = (b-t) • f t - c := by
      rw [smul_sub,smul_smul,mul_inv_cancel₀ ht'.ne',one_smul]
    have hc := h t ht
    rw [← hh,norm_smul,Real.norm_eq_abs,abs_of_pos ht'] at hc
    calc
      _ ≤ ε + M*(b-t) := hc
      _ = (b-t) * (ε * p t + M) := by unfold p; field_simp
  have hg : IntervalIntegrable (fun t => p t • c) volume a s :=
    (hpc.smul continuousOn_const).intervalIntegrable_of_Icc ha
  have hu : ‖∫ t in a..s, f t - p t • c‖ ≤ ∫ t in a..s, ε*p t + M :=
    intervalIntegral.norm_integral_le_of_norm_le ha
      (Eventually.of_forall (fun t ht => herr t ⟨ht.1.le,ht.2⟩))
      ((hi.const_mul ε).add intervalIntegrable_const)
  rw [intervalIntegral.integral_sub (hf.intervalIntegrable_of_Icc ha) hg,
    intervalIntegral.integral_smul_const, intervalIntegral.integral_add (hi.const_mul ε)
      intervalIntegrable_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, smul_eq_mul, hlog, mul_comm (s-a) M] at hu
  exact hu

/-- A cutoff at a constant multiple of the radius. -/
theorem integral_cutoff {b r δ M ε P : ℝ}
    (hr : 0 < r) (hδ : 0 < δ) (hrδ : r/δ ≤ 2*b)
    (hM : 0 ≤ M) {f : ℝ → ℂ} (hf : ContinuousOn f (Icc (-b) b)) (c : ℂ)
    (h₁ : ∀ t ∈ Icc (-b) b, r ≤ δ*(b-t) → ‖(b-t) • f t - c‖ ≤ ε + M*(b-t))
    (h₂ : ∀ t ∈ Icc (-b) b, ‖f t‖ ≤ P) :
    ‖(∫ t in -b..b, f t) + Real.log r • c‖ ≤ ε * (-Real.log r) +
      (ε * (Real.log (2*b) + Real.log δ) + M*(2*b) +
       ‖(Real.log (2*b)+Real.log δ) • c‖) + P*(r/δ) := by
  let s := b-r/δ
  have hs : s < b := sub_lt_self _ (div_pos hr hδ)
  have ha : -b ≤ s := by dsimp only [s]; linarith
  have hfl := hf.mono (Icc_subset_Icc_right hs.le)
  have hfr := hf.mono (Icc_subset_Icc_left ha)
  have hcomp := integral_compare ha hs hfl c (fun t ht =>
    h₁ t ⟨ht.1,ht.2.trans hs.le⟩ (by
      rw [mul_comm,← div_le_iff₀ hδ]
      dsimp only [s] at ht
      linarith only [ht.2]))
  have hs' : b-s = r/δ := by unfold s; ring
  have hr' : ‖∫ t in s..b, f t‖ ≤ P*(r/δ) := by
    rw [←hs',←abs_of_nonneg (sub_nonneg.mpr hs.le)]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    rw [uIoc_of_le hs.le]
    exact fun t ht => h₂ _ ⟨ha.trans ht.1.le,ht.2⟩
  let k := Real.log (2*b) + Real.log δ
  have hk : Real.log (b- -b)-Real.log (b-s) = k - Real.log r := by
    rw [hs',Real.log_div hr.ne' hδ.ne', show b- -b = 2*b by ring]
    unfold k
    ring
  rw [hk] at hcomp
  let X := ∫ t in -b..s, f t
  let Y := ∫ t in s..b, f t
  have heq : (∫ t in -b..b, f t) + Real.log r • c =
      (X-(k-Real.log r) • c + k • c) + Y := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hfl.intervalIntegrable_of_Icc ha) (hfr.intervalIntegrable_of_Icc hs.le), sub_smul]
    unfold X Y
    abel
  rw [heq]
  have hsum := (norm_add_le (X-(k-Real.log r) • c + k • c) Y).trans
    (add_le_add_left (norm_add_le (X-(k-Real.log r) • c) (k • c)) _)
  change ‖X-(k-Real.log r) • c‖ ≤ ε*(k-Real.log r)+M*(s- -b) at hcomp
  change ‖Y‖ ≤ _ at hr'
  change _ ≤ ε * (-Real.log r) + (ε*k + M*(2*b) + ‖k • c‖) + P*(r/δ)
  linarith only [hcomp,hsum,hr',mul_le_mul_of_nonneg_left hs.le hM]

end Short.Kneser.Seam
