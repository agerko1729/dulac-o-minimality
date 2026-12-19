module

public import SharpLN.PhaseRegular
public import SharpLN.AnnularGrid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Pullback and cover of a cut

The principal argument is used only to choose real parameters
and a finite set of centers. The angular grid includes both
sides of its discontinuity. Free radii are never discretized.
-/

namespace SharpLN.Annular.Phase

open SharpLN.AnnularRecursion
open Strip (β Λ)

noncomputable section

set_option autoImplicit false

variable {ι : Type*} [DecidableEq ι] {A : Product ι} {i : ι} {B : ℕ} (S : Phase A B i)

/-- Coordinates for the finite grid. The radial slots are left blank. -/
def gridPoint (A : Product ι) (z : ι → ℂ) : CutVar i → ℝ
  | .inl j => center A z j
  | .inr j => if j.val ∈ A.euler then 0 else (z j.val).im

def Covers (z : ι → ℂ) : Prop :=
  ‖z i‖ = ‖S.y i‖ ∧ ∀ k : CutVar i, |gridPoint A z k - gridPoint A S.y k| ≤ β B

def back (z : ι → ℂ) : CutVar i → ℝ
  | .inl j => (center A z j - center A S.y j) / β B
  | .inr j => if j.val ∈ A.euler then ‖z j.val‖ / phaseRadius B
    else ((z j.val).im - (S.y j.val).im) / β B

private theorem back_U (z : ι → ℂ) (j : ι) :
    S.U (complexify (S.back z)) j = center A z j := by
  have hb := (Strip.β_pos S.size).ne'
  simp only [U, complexify_apply, back, ← Complex.ofReal_mul, ← Complex.ofReal_add,
    mul_div_cancel₀ _ hb, add_sub_cancel]

private theorem back_V {z : ι → ℂ} (hz : ‖z i‖ = ‖S.y i‖) (j : ι) :
    S.V (complexify (S.back z)) j =
      if j ∈ A.euler then (‖z j‖ : ℂ) else ((z j).im : ℂ) := by
  have hr := (zero_lt_one.trans_le (radius_ge S.size)).ne'
  have hb := (Strip.β_pos S.size).ne'
  by_cases hi : j = i
  · subst j
    simp [V, S.euler, hz]
  by_cases hj : j ∈ A.euler <;>
    simp only [V, dite_eq_right hi, complexify_apply, back, hj, ↓reduceIte,
      ← Complex.ofReal_mul, ← Complex.ofReal_add, mul_div_cancel₀ _ hr,
      mul_div_cancel₀ _ hb, add_sub_cancel]

theorem chart_back {z : ι → ℂ} (hz : ‖z i‖ = ‖S.y i‖) : S.realChart (S.back z) = z := by
  funext j
  simp only [realChart, Function.comp_apply, chart, turn, S.back_U, S.back_V hz, center,
    signI, ↓reduceIte]
  by_cases hj : j ∈ A.euler
  · rw [ite_eq_left hj, ite_eq_left hj, ite_eq_left hj, mul_comm Complex.I]
    exact Complex.norm_mul_exp_arg_mul_I _
  · simp only [ite_eq_right hj]
    exact Complex.ext (by simp) (by simp)

theorem back_mem {z : ι → ℂ} (hz : z ∈ A.K (phaseRadius B)) (hc : S.Covers z) :
    complexify (S.back z) ∈ S.source.K 1 := by
  have hr := zero_lt_one.trans_le (radius_ge S.size)
  have hb := Strip.β_pos S.size
  have hdisc {a : ℝ} (ha : |a| ≤ β B) : ‖((a / β B : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hb, div_le_one hb]
    exact ha
  have hrad (j : Rest i) (hj : j.val ∈ A.euler) :
      ‖complexify (S.back z) (.inr j)‖ = ‖z j.val‖ / phaseRadius B := by
    rw [complexify_apply, back, ite_eq_left hj, Complex.norm_real, Real.norm_of_nonneg]
    exact div_nonneg (norm_nonneg _) hr.le
  constructor
  · intro k
    cases k with
    | inl j => exact hdisc (hc.2 (.inl j))
    | inr j =>
      by_cases hj : j.val ∈ A.euler
      · rw [hrad j hj, div_le_one hr]
        exact hz.1 _
      · rw [complexify_apply, back, ite_eq_right hj]
        apply hdisc
        simpa only [gridPoint, ite_eq_right hj] using hc.2 (.inr j)
  · intro k hk
    cases k with
    | inl j => exact (S.source_left j hk).elim
    | inr j =>
      have hj := (S.source_right j).mp hk
      obtain ⟨hne, hi⟩ := hz.2 j.val hj
      constructor
      · apply norm_pos_iff.mp
        rw [hrad j hj]
        exact div_pos (norm_pos_iff.mpr hne) hr
      · rw [hrad j hj, one_mul]
        change A.inner j.val / phaseRadius B ^ 2 ≤ ‖z j.val‖ / phaseRadius B
        rw [pow_two, ← div_div, div_le_div_iff_of_pos_right hr, div_le_iff₀ hr]
        rwa [mul_comm]

def cut (A : Product ι) (B : ℕ) (i : ι) (r : ℝ) : Set (ι → ℂ) :=
  {z | z ∈ A.K (phaseRadius B) ∧ ‖z i‖ = r}

def atCenter (hB : 2 ≤ B) (hi : i ∈ A.euler) {r : ℝ} (y : cut A B i r) : Phase A B i :=
  ⟨hi, hB, y.val, y.property.1⟩

theorem cover [Fintype ι] (hB : 2 ≤ B) (hi : i ∈ A.euler) (r : ℝ) :
    ∃ U : Finset (cut A B i r), (U.card : ℝ) ≤ (100 / β B) ^ (2 * Fintype.card ι) ∧
      ∀ z ∈ cut A B i r, ∃ y ∈ U, (atCenter hB hi y).Covers z := by
  let f : cut A B i r → CutVar i → ℝ := fun z => gridPoint A z.val
  have hf (z : cut A B i r) (k : CutVar i) : |f z k| ≤ 8 := by
    have hh (j : ι) : ‖z.val j‖ ≤ 8 := by
      have ha := z.property.1.1 j
      unfold phaseRadius at ha
      linarith [margin_small hB]
    cases k with
    | inl j =>
      simp only [f, gridPoint, center]
      split
      · exact (Complex.abs_arg_le_pi _).trans (by linarith [Real.pi_le_four])
      · exact (Complex.abs_re_le_norm _).trans (hh j)
    | inr j =>
      simp only [f, gridPoint]
      split
      · norm_num
      · exact (Complex.abs_im_le_norm _).trans (hh j.val)
  have hn : Fintype.card (CutVar i) ≤ 2 * Fintype.card ι := by rw [var_card]; omega
  obtain ⟨U, hU, hu⟩ := AnnularCharts.cut_cover hB hn f hf
  refine ⟨U, hU, fun z hz => ?_⟩
  obtain ⟨y, hy, hh⟩ := hu ⟨z, hz⟩
  exact ⟨y, hy, hz.2.trans y.property.2.symm, fun k => (hh k).le⟩

end

end SharpLN.Annular.Phase
