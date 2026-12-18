module
public import LeafChartQuestion
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

/-! # The incoming coordinate is increasing and maps the open interval onto itself -/

@[expose] public section
noncomputable section
open Set Real
namespace Speissegger.LeafChart
open Question
open Example (unit)
set_option autoImplicit false

theorem analytic : AnalyticOnNhd ℝ changeCoord (Iio 1) := by
  intro t ht
  have hi : AnalyticAt ℝ (fun t : ℝ => t) t := analyticAt_id
  have hs : AnalyticAt ℝ (fun t : ℝ => 1-t) t := analyticAt_const.sub hi
  have hu : AnalyticAt ℝ (fun t : ℝ => 1/(1-t)) t :=
    analyticAt_const.div hs (sub_ne_zero.mpr (show t < 1 from ht).ne')
  exact hi.add (((analyticAt_const.mul hi).mul (hs.pow 3)).mul (analyticAt_sin.comp hu))

theorem at_zero : changeCoord 0 = 0 := by simp [changeCoord]

private theorem abs_prod {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) : |x*y| ≤ 1 := by
  rw [abs_mul]
  simpa only [one_mul] using (mul_le_mul hx hy (abs_nonneg _) zero_le_one)

theorem increasing : StrictMonoOn changeCoord (Ico 0 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Ico 0 1) (analytic.continuousOn.mono (fun _ h => h.2))
  intro t ht
  obtain ⟨ht₀,ht₁⟩ := interior_subset ht
  have hn : 1-t ≠ 0 := sub_ne_zero.mpr ht₁.ne'
  let q := 1/(1-t)
  have he : HasDerivAt changeCoord
      (1+((1-t)^3*sin q - 3*(t*((1-t)^2*sin q)) + t*((1-t)*cos q))/8) t := by
    have hi := hasDerivAt_id' t
    have hw := HasDerivAt.const_sub 1 hi
    have hy := ((hasDerivAt_const t (1:ℝ)).div hw hn).sin
    apply (hi.add (((hi.const_mul (1/8)).mul (hw.pow 3)).mul hy)).congr_deriv
    dsimp [q]
    field_simp
    ring
  have hu : |1-t| ≤ 1 := abs_le.mpr ⟨by linarith,by linarith⟩
  have hv : |t| ≤ 1 := abs_le.mpr ⟨by linarith,ht₁.le⟩
  have hb (n : ℕ) : |(1-t)^n| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hu
  have h₁ := (abs_le.mp (abs_prod (hb 3) (abs_sin_le_one q))).1
  have h₂ := (abs_le.mp (abs_prod hv (abs_prod (hb 2) (abs_sin_le_one q)))).2
  have h₃ := (abs_le.mp (abs_prod hv (abs_prod hu (abs_cos_le_one q)))).1
  rw [he.deriv]
  linarith only [h₁,h₂,h₃]

theorem near_one {t : ℝ} (ht : t ∈ unit) :
    t - (1-t)/8 ≤ changeCoord t ∧ changeCoord t ≤ t + (1-t)/8 := by
  have hu : |1-t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.2],by linarith [ht.1]⟩
  have hv : |t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1],ht.2.le⟩
  have hw := abs_le.mp (abs_prod hv (abs_prod (abs_prod hu hu) (abs_sin_le_one (1/(1-t)))))
  have hp : 0 ≤ (1-t)/8 := by linarith [ht.2]
  have hlo := mul_le_mul_of_nonneg_left hw.1 hp
  have hhi := mul_le_mul_of_nonneg_left hw.2 hp
  unfold changeCoord
  constructor <;> nlinarith only [hlo,hhi]

theorem maps {t : ℝ} (ht : t ∈ unit) : changeCoord t ∈ unit := by
  have hlo := increasing ⟨le_rfl,zero_lt_one⟩ ⟨ht.1.le,ht.2⟩ ht.1
  rw [at_zero] at hlo
  exact ⟨hlo,by linarith [(near_one ht).2,ht.2]⟩

theorem onto_unit : changeCoord '' unit = unit := by
  refine Subset.antisymm (by rintro _ ⟨t,ht,rfl⟩; exact maps ht) ?_
  intro v hv
  let t := (v+1)/2
  have ht : t ∈ unit := ⟨by dsimp [t]; linarith [hv.1],by dsimp [t]; linarith [hv.2]⟩
  have hu : v < changeCoord t := by
    have hl := (near_one ht).1
    dsimp [t] at hl ⊢
    linarith [hv.2]
  have hc : ContinuousOn changeCoord (Icc 0 t) :=
    analytic.continuousOn.mono (fun _ h => h.2.trans_lt ht.2)
  obtain ⟨w,hw,he⟩ := intermediate_value_Ioo ht.1.le hc ⟨by rw [at_zero]; exact hv.1,hu⟩
  exact ⟨w,⟨hw.1,hw.2.trans ht.2⟩,he⟩

end Speissegger.LeafChart
