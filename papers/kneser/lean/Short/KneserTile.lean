import Short.KneserLocal
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds

/-! The half-open fundamental domain of Kneser's superlogarithm. The
right edge is omitted since it is identified with the left edge by exp. -/

noncomputable section

namespace Short.Kneser

open Set Function Filter
open scoped Topology

def tile (a : ℝ) : Set ℂ := {z | a ≤ z.re ∧ ‖z‖ < Real.exp a}

def develop (a : ℝ) (F : ℂ → ℂ) (p : tile a × ℤ) : ℂ :=
  F p.1 + p.2

structure Tiling (a : ℝ) (F : ℂ → ℂ) : Prop where
  analytic : AnalyticOnNhd ℂ F (tile a)
  seam : ∀ z ∈ tile a, z.re = a →
    ∀ᶠ w in 𝓝 z, F (Complex.exp w) = F w + 1
  bijective : Bijective (develop a F)

/-- The real part of the first upper fixed point of the exponential. -/
structure FirstFixedPoint (a : ℝ) : Prop where
  pos : 0 < a
  lt_one : a < 1
  endpoint : Real.exp a * Real.cos (Real.sqrt ((Real.exp a)^2 - a^2)) = a

variable {a : ℝ} {F : ℂ → ℂ}

theorem FirstFixedPoint.exp_lt_pi (ha : FirstFixedPoint a) : Real.exp a < Real.pi := by
  linarith [Real.exp_lt_exp.mpr ha.lt_one, Real.exp_one_lt_three, Real.pi_gt_three]

theorem FirstFixedPoint.exp_re (ha : FirstFixedPoint a)
    {z : ℂ} (hz : z ∈ tile a) (he : z.re = a) : a < (Complex.exp z).re := by
  let b := Real.sqrt ((Real.exp a)^2 - a^2)
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  have hab : a < Real.exp a := lt_of_lt_of_le (by linarith) (Real.add_one_le_exp a)
  have hb2 : b^2 = (Real.exp a)^2 - a^2 :=
    Real.sq_sqrt (by nlinarith [ha.pos])
  have hbb : b ≤ Real.exp a := by nlinarith [ha.pos]
  have hz2 : ‖z‖^2 = a^2 + z.im^2 := by rw [Complex.sq_norm, Complex.normSq_apply, he]; ring
  have him : |z.im| < b := by
    have hh := hz.2
    nlinarith [norm_nonneg z, sq_abs z.im, abs_nonneg z.im, ha.pos]
  have hlt := Real.strictAntiOn_cos
    (show |z.im| ∈ Icc 0 Real.pi from ⟨abs_nonneg _, by linarith [ha.exp_lt_pi]⟩)
    (show b ∈ Icc 0 Real.pi from ⟨hb, by linarith [ha.exp_lt_pi]⟩) him
  rw [Real.cos_abs] at hlt
  rw [Complex.exp_re, he]
  exact lt_of_eq_of_lt ha.endpoint.symm (mul_lt_mul_of_pos_left hlt (Real.exp_pos _))

theorem FirstFixedPoint.mem_real (ha : FirstFixedPoint a)
    {x : ℝ} (hx : x ∈ Ico a (Real.exp a)) : (x : ℂ) ∈ tile a := by
  simpa [tile, abs_of_nonneg (le_trans ha.pos.le hx.1)] using hx

theorem Tiling.shift_inj (hF : Tiling a F) {z w : ℂ}
    (hz : z ∈ tile a) (hw : w ∈ tile a) (k l : ℤ)
    (he : F z + k = F w + l) : z = w ∧ k = l := by
  have h : ((⟨z,hz⟩, k) : tile a × ℤ) = (⟨w,hw⟩, l) := hF.bijective.1
    (show develop a F (⟨z,hz⟩, k) = develop a F (⟨w,hw⟩, l) from he)
  exact ⟨congrArg (fun p : tile a × ℤ => (p.1 : ℂ)) h, congrArg Prod.snd h⟩

/-- A point near the left seam is represented either directly or by
its exponential with translation number decremented by one. -/
theorem Tiling.near (hF : Tiling a F) (ha : FirstFixedPoint a)
    {z : ℂ} (hz : z ∈ tile a) :
    ∀ᶠ w in 𝓝 z, ‖w‖ < Real.exp a ∧
      (w.re < a → Complex.exp w ∈ tile a ∧ F (Complex.exp w) = F w + 1) := by
  have hb : ∀ᶠ w in 𝓝 z, ‖w‖ < Real.exp a :=
    continuous_norm.continuousAt.eventually_lt continuousAt_const hz.2
  rcases eq_or_lt_of_le hz.1 with he | hlt
  · have hh := ha.exp_re hz he.symm
    have hq : ∀ᶠ w in 𝓝 z, a < (Complex.exp w).re :=
      continuousAt_const.eventually_lt
        (Complex.continuous_re.comp Complex.continuous_exp).continuousAt hh
    filter_upwards [hb, hq, hF.seam z hz he.symm] with w hw hq' hF'
    refine ⟨hw, fun hwa => ⟨⟨hq'.le, ?_⟩, hF'⟩⟩
    rwa [Complex.norm_exp, Real.exp_lt_exp]
  · have hq : ∀ᶠ w in 𝓝 z, a < w.re :=
      continuousAt_const.eventually_lt Complex.continuous_re.continuousAt hlt
    filter_upwards [hb, hq] with w hw hq'
    exact ⟨hw, fun hwa => (not_lt_of_ge hq'.le hwa).elim⟩

theorem Tiling.deriv_ne_zero (hF : Tiling a F) (ha : FirstFixedPoint a)
    {z : ℂ} (hz : z ∈ tile a) : deriv F z ≠ 0 := by
  let U := {w : ℂ | ‖w‖ < Real.exp a ∧
    (w.re < a → Complex.exp w ∈ tile a ∧ F (Complex.exp w) = F w + 1)}
  have hU : U ∈ 𝓝 z := hF.near ha hz
  apply deriv_ne_zero_of_locally_inj (hF.analytic z hz) hU
  intro u hu v hv he
  rcases lt_or_ge u.re a with hlu | hru <;> rcases lt_or_ge v.re a with hlv | hrv
  · have h := (hF.shift_inj (hu.2 hlu).1 (hv.2 hlv).1 0 0
        (by rw [(hu.2 hlu).2, (hv.2 hlv).2, he])).1
    have hix (x : ℂ) (hx : x ∈ U) : -Real.pi < x.im ∧ x.im < Real.pi :=
      abs_lt.mp ((Complex.abs_im_le_norm x).trans_lt (hx.1.trans ha.exp_lt_pi))
    exact Complex.exp_inj_of_neg_pi_lt_of_le_pi
      (hix u hu).1 (hix u hu).2.le (hix v hv).1 (hix v hv).2.le h
  · have h := (hF.shift_inj (hu.2 hlu).1 ⟨hrv,hv.1⟩ 0 1
        (by simp [(hu.2 hlu).2, he])).2
    omega
  · have h := (hF.shift_inj ⟨hru,hu.1⟩ (hv.2 hlv).1 1 0
        (by simp [(hv.2 hlv).2, he])).2
    omega
  · exact (hF.shift_inj ⟨hru,hu.1⟩ ⟨hrv,hv.1⟩ 0 0 (by rw [he])).1

end Short.Kneser
