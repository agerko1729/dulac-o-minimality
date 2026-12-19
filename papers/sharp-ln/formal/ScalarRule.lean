module

public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Order.Interval.Set.Nat

/-! # The analytic scalar rule of §11.6 on a fixed interval -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Pfaffian.Fixed

def G : Set ℝ := Ioo (-1) 1

def a (n : ℕ) := 1 + (n : ℝ)⁻¹

def phase (n : ℕ) (y : ℝ) := (1 + y) / (a n - y)

def h (n : ℕ) (y : ℝ) :=
  y + Real.sin (Real.pi * phase n y) / (2 * Real.pi * (n : ℝ)^2 * (a n + 1))

def rate (n : ℕ) (y : ℝ) :=
  1 + Real.cos (Real.pi * phase n y) / (2 * (n : ℝ)^2 * (a n - y)^2)

def rule (n : ℕ) (y : ℝ) := (rate n y)⁻¹

variable {n : ℕ} {y : ℝ}

theorem a_gt (hn : 2 ≤ n) : 1 < a n := by
  unfold a
  have : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  linarith [inv_pos.mpr this]

theorem analytic_h (hy : y < a n) : AnalyticAt ℝ (h n) y := by
  have h₁ := (sub_pos.mpr hy).ne'
  unfold h phase
  simp only [div_eq_mul_inv]
  fun_prop

theorem deriv_h (hn : 2 ≤ n) (hy : y < a n) : HasDerivAt (h n) (rate n y) y := by
  have h₁ := (sub_pos.mpr hy).ne'
  have h₂ : a n + 1 ≠ 0 := by linarith [a_gt hn]
  have h₃ : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hp : HasDerivAt (phase n) ((a n + 1) / (a n - y)^2) y := by
    convert ((hasDerivAt_id' y).const_add 1).div ((hasDerivAt_id' y).const_sub (a n)) h₁ using 1 <;>
      first | rfl | ring
  convert (hasDerivAt_id' y).add (((hp.const_mul Real.pi).sin).div_const
    (2 * Real.pi * (n : ℝ)^2 * (a n + 1))) using 1 <;>
    first | rfl | (unfold rate; field_simp)

theorem rate_gt (hn : 2 ≤ n) (hy : y ∈ G) : 1/2 < rate n y := by
  have h₁ : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have h₂ : 1 < (a n - y) * n := by
    apply (div_lt_iff₀ h₁).mp
    unfold a
    rw [one_div]
    linarith [hy.2]
  have h₃ : 1 < (n : ℝ)^2 * (a n - y)^2 := by
    rw [← mul_pow,mul_comm (n : ℝ)]
    nlinarith
  have hd : 0 < 2 * (n : ℝ)^2 * (a n - y)^2 := by linarith
  have ht : -(1/2) < Real.cos (Real.pi * phase n y) / (2 * (n : ℝ)^2 * (a n - y)^2) :=
    (lt_div_iff₀ hd).mpr (by linarith [Real.neg_one_le_cos (Real.pi * phase n y)])
  unfold rate
  linarith

theorem analytic_rule (hn : 2 ≤ n) : AnalyticOnNhd ℝ (rule n) G := by
  intro y hy
  have hr : rate n y ≠ 0 := by linarith [rate_gt hn hy]
  apply AnalyticAt.inv _ hr
  have h₁ := (sub_pos.mpr (hy.2.trans (a_gt hn))).ne'
  have h₂ : 2 * (n : ℝ)^2 * (a n - y)^2 ≠ 0 := by positivity
  unfold rate phase
  fun_prop

theorem bijective (hn : 2 ≤ n) : BijOn (h n) G G := by
  have hlo : h n (-1) = -1 := by simp [h,phase]
  have hhi : h n 1 = 1 := by
    have he : phase n 1 = (↑(2*n) : ℝ) := by norm_num [phase,a,div_inv_eq_mul]
    rw [h,he,mul_comm Real.pi,Real.sin_nat_mul_pi,zero_div,add_zero]
  let I := Icc (-1:ℝ) 1
  have hc : ContinuousOn (h n) I := fun _ hy =>
    (analytic_h (hy.2.trans_lt (a_gt hn))).continuousAt.continuousWithinAt
  have hs : StrictMonoOn (h n) I := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hc
    intro x hx
    rw [interior_Icc] at hx
    rw [(deriv_h hn (hx.2.trans (a_gt hn))).deriv]
    linarith [rate_gt hn hx]
  have he : h n '' G = G := by
    rw [G,hc.image_Ioo_of_strictMonoOn (by norm_num) hs,hlo,hhi]
  exact ⟨fun _ hy => he ▸ mem_image_of_mem _ hy,hs.injOn.mono Ioo_subset_Icc_self,
    fun _ hy => he.symm ▸ hy⟩

/-- Outside the interval this representative is immaterial. -/
def f (n : ℕ) (x : ℝ) := sInf {y ∈ G | h n y = x}

theorem inverse (hn : 2 ≤ n) (hy : y ∈ G) : f n (h n y) = y := by
  have he : {z ∈ G | h n z = h n y} = {y} := by
    ext z
    exact ⟨fun hz => (bijective hn).2.1 hz.1 hy hz.2,fun e => e.symm ▸ ⟨hy,rfl⟩⟩
  rw [f,he,csInf_singleton]

theorem image_inverse (hn : 2 ≤ n) (hy : y ∈ G) : f n y ∈ G ∧ h n (f n y) = y := by
  obtain ⟨x,hx,rfl⟩ := (bijective hn).2.2 hy
  rw [inverse hn hx]
  exact ⟨hx,rfl⟩

theorem scalar (hn : 2 ≤ n) : f n '' G = G ∧ AnalyticOnNhd ℝ (f n) G ∧
    ∀ x ∈ G, HasDerivAt (f n) (rule n (f n x)) x := by
  have ha : AnalyticOnNhd ℝ (f n) G := by
    intro x hx
    obtain ⟨z,hz,rfl⟩ := (bijective hn).2.2 hx
    have h₁ := hz.2.trans (a_gt hn)
    have h₂ : deriv (h n) z ≠ 0 := by rw [(deriv_h hn h₁).deriv]; linarith [rate_gt hn hz]
    apply (analyticAt_comp_iff_of_deriv_ne_zero (analytic_h h₁) h₂).mp
    refine analyticAt_id.congr ?_
    filter_upwards [isOpen_Ioo.mem_nhds hz] with t ht
    exact (inverse hn ht).symm
  refine ⟨Subset.antisymm (by rintro _ ⟨z,hz,rfl⟩; exact (image_inverse hn hz).1)
    (fun z hz => ⟨h n z,(bijective hn).1 hz,inverse hn hz⟩),ha,fun x hx => ?_⟩
  have hz := (image_inverse hn hx).1
  apply HasDerivAt.of_local_left_inverse (ha _ hx).continuousAt
    (deriv_h hn (hz.2.trans (a_gt hn))) (by linarith [rate_gt hn hz])
  filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
  exact (image_inverse hn ht).2

end Pfaffian.Fixed
