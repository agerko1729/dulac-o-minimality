module

public import SharpLN.CurveReduction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Enlarging light bands

Average two translates of an area measure in logarithmic
depth. Leave room in the total mass budget for two small endpoint
atoms. Every light open band of width greater than one then has
a quarter-unit buffer on both sides, and the unshifted area in
the enlarged closed band is still small.
-/

namespace SharpLN.Annular.ShiftedArea

open Set MeasureTheory
open scoped NNReal

noncomputable section

set_option autoImplicit false

variable (ν : Measure ℝ) [IsFiniteMeasure ν] {ε L : ℝ}

def up (x : ℝ) := x + 1 / 2

def down (x : ℝ) := x - 1 / 2

def shift (ε L : ℝ) : Measure ℝ :=
  (1 / 4 : ℝ≥0) • (ν.map up + ν.map down) +
  (3 * ε).toNNReal • (Measure.dirac (1 / 4) + Measure.dirac (L - 1 / 4))

instance : IsFiniteMeasure (shift ν ε L) := by unfold shift; infer_instance

theorem formula (hε : 0 ≤ ε) {S : Set ℝ} (hs : MeasurableSet S) :
    (shift ν ε L).real S =
      1 / 4 * (ν.real (up ⁻¹' S) + ν.real (down ⁻¹' S)) +
      3 * ε * ((Measure.dirac (1 / 4)).real S + (Measure.dirac (L - 1 / 4)).real S) := by
  have hu : Measurable up := measurable_id.add_const _
  have hd : Measurable down := measurable_id.sub_const _
  rw [shift, measureReal_add_apply, measureReal_nnreal_smul_apply, measureReal_nnreal_smul_apply,
    measureReal_add_apply, measureReal_add_apply, map_measureReal_apply hu hs, map_measureReal_apply hd hs,
    Real.coe_toNNReal _ (by positivity : 0 ≤ 3 * ε)]
  norm_num

theorem total (hε : 0 ≤ ε) :
    (shift ν ε L).real univ = ν.real univ / 2 + 6 * ε := by
  rw [formula ν hε MeasurableSet.univ]
  simp [Measure.real]
  ring

private theorem dirac_one {x : ℝ} {S : Set ℝ} (hx : x ∈ S) :
    (Measure.dirac x).real S = 1 := by simp [Measure.real, hx]

theorem buffer {u v : ℝ} (hu : 0 < u) (hv : v < L) (huv : u + 1 < v) (hε : 0 < ε)
    (h : (shift ν ε L).real (Ioo u v) ≤ 2 * ε) :
    0 ≤ u - 1 / 4 ∧ v + 1 / 4 ≤ L ∧ ν.real (Icc (u - 1 / 4) (v + 1 / 4)) ≤ 8 * ε := by
  let S := Ioo u v
  have hm : 0 ≤ ν.real (up ⁻¹' S) + ν.real (down ⁻¹' S) :=
    add_nonneg measureReal_nonneg measureReal_nonneg
  have h₁ : 0 ≤ (Measure.dirac (1 / 4)).real S := measureReal_nonneg
  have h₂ : 0 ≤ (Measure.dirac (L - 1 / 4)).real S := measureReal_nonneg
  change (shift ν ε L).real S ≤ 2 * ε at h
  rw [formula ν hε.le measurableSet_Ioo] at h
  have hp : 0 < 3 * ε := by linarith
  have hn : (Measure.dirac (1 / 4)).real S + (Measure.dirac (L - 1 / 4)).real S < 1 := by
    apply (mul_lt_mul_iff_right₀ hp).mp
    linarith
  refine ⟨?_, ?_, ?_⟩
  · by_contra! ht
    have he : 1 / 4 ∈ S := ⟨by linarith, by linarith⟩
    rw [dirac_one he] at hn
    linarith
  · by_contra! ht
    have he : L - 1 / 4 ∈ S := ⟨by linarith, by linarith⟩
    rw [dirac_one he] at hn
    linarith
  have hs : Icc (u - 1 / 4) (v + 1 / 4) ⊆ up ⁻¹' S ∪ down ⁻¹' S := by
    rintro t ⟨ht, ht'⟩
    by_cases hi : t ≤ u + 1 / 2
    · left
      change u < t + 1 / 2 ∧ t + 1 / 2 < v
      constructor <;> linarith
    · right
      change u < t - 1 / 2 ∧ t - 1 / 2 < v
      constructor <;> linarith
  refine ((measureReal_mono hs).trans (measureReal_union_le _ _)).trans ?_
  linarith [mul_nonneg hp.le (add_nonneg h₁ h₂)]

end

end SharpLN.Annular.ShiftedArea
