module

public import SharpLN.OrdinaryFactor
public import SharpLN.OrdinaryTangent
import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

/-!
# All graph points have the same endpoint

The endpoint takes the graph to the fiber value at the
box center. This follows from cancellation on horizontal
directions and the mean value theorem.
-/

namespace SharpLN.Ordinary.LocalGraph

open MvPolynomial AnnularRecursion Function

noncomputable section

set_option autoImplicit false

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
  {a : I → ℝ} {B : ℕ} (H : LocalGraph I J a B) (T : ℕ)

theorem emb_box {x : I → ℝ} (hx : x ∈ Metric.closedBall a (boxSize B T)) :
    H.emb x ∈ box a B T := by
  refine ⟨fun j => ?_, H.bounded x (Metric.closedBall_subset_closedBall (boxSize_le H.size T) hx)⟩
  change |a j - x j| ≤ _
  rw [abs_sub_comm, ← Real.norm_eq_abs]
  exact (norm_le_pi_norm (x - a) j).trans (by simpa [dist_eq_norm] using hx)

theorem endpoint_center : H.endpoint T (H.emb a) = H.val a := by
  let s := boxSize B T
  let z := travel a s (H.emb a)
  have hv (j : Extended I J) : MvPolynomial.eval z (H.speed s j) = 0 := by
    simp [speed, z, emb]
  have hd (p : MvPolynomial (Extended I J) ℝ) : MvPolynomial.eval z (PathPolynomial.diff (H.speed s) p) = 0 := by
    rw [← gradient_diff]
    have he : (fun j => MvPolynomial.eval z (H.speed s j)) = 0 := funext hv
    rw [he, map_zero]
  funext k
  let p : MvPolynomial (Extended I J) ℝ := X (.inl (.inr k))
  change (∑' n, MvPolynomial.eval z (lie (H.speed s) p n)) = _
  rw [tsum_eq_single 0]
  · simp [lie, p, z, emb]
  · rintro (_ | n) hn
    · exact (hn rfl).elim
    · simp [lie, hd]

theorem endpoint_emb {x : I → ℝ} (hx : x ∈ Metric.ball a (boxSize B T)) :
    H.endpoint T (H.emb x) = H.val a := by
  have hg (y : I → ℝ) (hy : y ∈ Metric.ball a (boxSize B T)) :
      HasFDerivAt (H.endpoint T ∘ H.emb) (0 : (I → ℝ) →L[ℝ] (J → ℝ)) y := by
    have hm := Metric.ball_subset_ball (boxSize_le H.size T) hy
    have hb := H.emb_box T (Metric.ball_subset_closedBall hy)
    have hd := ((H.endpoint_smooth T hb).differentiableAt (by simp)).hasFDerivAt.comp y
      (H.emb_diff hm).hasFDerivAt
    have he : (fderiv ℝ (H.endpoint T) (H.emb y)).comp (fderiv ℝ H.emb y) = 0 := by
      apply ContinuousLinearMap.ext
      intro w
      simp [H.emb_deriv hm, frame, map_sum, map_smul, H.endpoint_kills T hb (H.emb_flat T hm)]
    rwa [he] at hd
  have hc := (convex_ball a _).is_const_of_fderivWithin_eq_zero
    (fun y hy => (hg y hy).differentiableAt.differentiableWithinAt)
    (fun y hy => (hg y hy).hasFDerivWithinAt.fderivWithin (Metric.isOpen_ball.uniqueDiffOn y hy))
    hx (Metric.mem_ball_self (boxSize_pos H.size T))
  exact hc.trans (H.endpoint_center T)

end
end SharpLN.Ordinary.LocalGraph
