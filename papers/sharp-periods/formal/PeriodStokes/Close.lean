module

public import PeriodStokes.Body
public import Mathlib.Topology.UniformSpace.HeineCantor

@[expose] public section

/-!
# Uniform approximation on the original body
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Stokes

open Set Filter
open scoped Topology InnerProductSpace

namespace Body

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (B : Body E)

theorem below (t : ℝ) (ht : 0 ≤ t) (x : B.S) : B.value t x ≤ B.g x := by
  apply (B.score_le t x (B.point t x) x).trans
  unfold candidate penalty
  linarith [mul_nonneg ht (sq_nonneg ‖B.point t x-x.val‖)]

theorem close (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ t : ℝ in atTop, ∀ x : B.S, |B.value t x - B.g x| ≤ ε := by
  let : CompactSpace B.S := isCompact_iff_compactSpace.mp B.compact
  have hu := CompactSpace.uniformContinuous_of_continuous B.g.continuous
  obtain ⟨δ,hd,hδ⟩ := Metric.uniformContinuous_iff.mp hu ε he
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn B.g.continuous.continuousOn
  filter_upwards [eventually_ge_atTop 0,eventually_ge_atTop (2*C/δ^2)] with t ht ht'
  intro x
  obtain ⟨y,hy⟩ := B.score_eq t x x
  have hlo := B.score_max t x x x.property
  rw [hy,candidate,penalty,sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,sub_zero] at hlo
  rw [abs_sub_le_iff]
  refine ⟨by linarith [B.below t ht x],?_⟩
  by_cases h : dist x y < δ
  · have hxy := hδ h
    rw [Real.dist_eq,abs_lt] at hxy
    linarith [mul_nonneg ht (sq_nonneg ‖x.val-y.val‖)]
  · have hh : δ ≤ ‖x.val-y.val‖ := by simpa [Subtype.dist_eq,dist_eq_norm] using le_of_not_gt h
    have ht'' := (div_le_iff₀ (sq_pos_of_pos hd)).mp ht'
    have hm := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd.le hh 2) ht
    have hx := hC x (mem_univ x)
    have hv := hC y (mem_univ y)
    rw [Real.norm_eq_abs,abs_le] at hx hv
    linarith

end Body

end SharpPeriods.Stokes
