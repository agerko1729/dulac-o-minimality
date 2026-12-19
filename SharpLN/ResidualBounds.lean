module

public import SharpLN.LocalSheet

@[expose] public section

/-!
# Vanishing from a local differential inequality (§6)

On sufficiently small balls the mean value inequality
improves the maximum of the residual by a strict factor.
This proves vanishing without constructing a flow.
-/

namespace SharpLN.Presentation.RankSlice

open Module Set Filter Metric Function
open scoped Topology

set_option autoImplicit false

noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem vanishes {f : E → F} {a : E} {M : ℝ} (hM : 0 ≤ M) (ha : f a = 0)
    (hf : ∀ᶠ x in 𝓝 a, DifferentiableAt ℝ f x ∧ ‖fderiv ℝ f x‖ ≤ M*‖f x‖) :
    ∀ᶠ x in 𝓝 a, f x = 0 := by
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp hf
  let s := min (r/2) (1/(M+1))
  have hp : 0 < s := lt_min (by positivity) (by positivity)
  have hl : s < r := (min_le_left _ _).trans_lt (by linarith)
  have hm : M*s < 1 := by
    have := (le_div_iff₀ (by positivity : 0 < M+1)).mp (show s ≤ 1/(M+1) from min_le_right _ _)
    nlinarith
  let T := closedBall a s
  have he : a ∈ T := mem_closedBall_self hp.le
  have hd (x) (hx : x ∈ T) := hs (closedBall_subset_ball hl hx)
  have hc : ContinuousOn (fun x => ‖f x‖) T := fun x hx =>
    (hd x hx).1.continuousAt.norm.continuousWithinAt
  obtain ⟨z,hz,hz'⟩ := (isCompact_closedBall a s).exists_isMaxOn ⟨a,he⟩ hc
  have hb (x) (hx : x ∈ T) : ‖fderiv ℝ f x‖ ≤ M*‖f z‖ :=
    (hd x hx).2.trans (mul_le_mul_of_nonneg_left (hz' hx) hM)
  have h := (convex_closedBall a s).norm_image_sub_le_of_norm_fderiv_le
    (fun x hx => (hd x hx).1) hb he hz
  rw [ha,sub_zero,← dist_eq_norm] at h
  have h' := h.trans (mul_le_mul_of_nonneg_left (show dist z a ≤ s from hz)
    (mul_nonneg hM (norm_nonneg _)))
  have hzero : ‖f z‖ ≤ 0 := by
    by_contra! hh
    have := mul_lt_mul_of_pos_right hm hh
    nlinarith
  filter_upwards [closedBall_mem_nhds a hp] with x hx
  exact norm_le_zero_iff.mp ((hz' hx).trans hzero)

end

end SharpLN.Presentation.RankSlice
