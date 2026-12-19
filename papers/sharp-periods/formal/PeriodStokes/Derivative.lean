module

public import PeriodStokes.Concave
public import Mathlib.Analysis.Calculus.FDeriv.Basic

@[expose] public section

/-!
# Differentiability with a quadratic remainder
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Stokes

open Set Filter
open scoped Topology InnerProductSpace

namespace Body

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (B : Body E) (t : ℝ) (x h z : E)

theorem score_add : B.score t (x+h) z - B.score t x z =
    4*t*⟪z-x,h⟫_ℝ - 2*t*‖h‖^2 := by
  unfold score
  rw [← sub_sub,norm_sub_sq_real]
  ring

def linear : E →L[ℝ] ℝ := (4*t) • innerSL ℝ (B.point t x-x)

theorem remainder (ht : 0 < t) :
    ‖B.value t (x+h) - B.value t x - B.linear t x h‖ ≤ 16*t*‖h‖^2 := by
  let y := B.point t (x+h)
  let w := B.point t x
  have hlo : 4*t*⟪w-x,h⟫_ℝ - 2*t*‖h‖^2 ≤ B.value t (x+h) - B.value t x := by
    rw [← B.score_add]
    exact sub_le_sub_right (B.score_max t (x+h) w (B.point_mem t x)) _
  have hhi : B.value t (x+h) - B.value t x ≤ 4*t*⟪y-x,h⟫_ℝ - 2*t*‖h‖^2 := by
    rw [← B.score_add]
    exact sub_le_sub_left (B.score_max t x y (B.point_mem t (x+h))) _
  have hd : ‖y-w‖ ≤ 4*‖h‖ := by simpa [y,w] using B.point_dist t (x+h) x ht
  have hn := (real_inner_le_norm (y-w) h).trans (mul_le_mul_of_nonneg_right hd (norm_nonneg h))
  have hu := mul_le_mul_of_nonneg_left hn ht.le
  change ‖B.value t (x+h) - B.value t x - 4*t*⟪w-x,h⟫_ℝ‖ ≤ _
  rw [Real.norm_eq_abs,abs_le]
  have hp := mul_nonneg ht.le (sq_nonneg ‖h‖)
  simp only [inner_sub_left] at hlo hhi hu ⊢
  constructor <;> linarith

theorem derivative (ht : 0 < t) : HasFDerivAt (B.value t) (B.linear t x) x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero,Asymptotics.isLittleO_iff]
  intro ε he
  have hc : Continuous (fun h : E => 16*t*‖h‖) := continuous_const.mul continuous_norm
  have hs : ∀ᶠ h : E in 𝓝 0, 16*t*‖h‖ < ε :=
    hc.continuousAt.eventually_lt continuousAt_const (by simpa using he)
  filter_upwards [hs] with h hh
  exact (B.remainder t x h ht).trans (by
    rw [pow_two,← mul_assoc]
    exact mul_le_mul_of_nonneg_right hh.le (norm_nonneg h))

theorem linear_lipschitz (ht : 0 < t) : ∃ K, LipschitzWith K (B.linear t) := by
  have hl := ((innerSL ℝ (E := E)).lipschitzWith.comp ((B.point_lipschitz t ht).sub LipschitzWith.id))
  exact ⟨_,(lipschitzWith_smul (4*t)).comp hl⟩

end Body

end SharpPeriods.Stokes
