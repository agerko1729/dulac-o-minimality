module

public import SharpLN.OrdinaryFields
public import SharpLN.OrdinaryFlatGraph
import Mathlib.Analysis.Calculus.ContDiff.Operations

@[expose] public section

/-!
# Flatness of the lifted fields over the real graph

Freeze the velocity before taking brackets and jets. On the
graph, the horizontal and velocity-weighted fields correspond
to constant parameter directions.
-/

namespace SharpLN.Ordinary.LocalGraph

open AnnularRecursion MvPolynomial PathPolynomial

noncomputable section

set_option autoImplicit false

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
  {a : I → ℝ} {B : ℕ} (H : LocalGraph I J a B)

def emb (x : I → ℝ) := Sum.elim x (H.val x)

def frozen (v x : I → ℝ) : Extended I J → ℝ := Sum.elim (H.emb x) v

theorem frozen_smooth (v : I → ℝ) {x : I → ℝ} (hx : x ∈ Metric.ball a (margin B)) :
    ContDiffAt ℝ 2 (H.frozen v) x := by
  apply contDiffAt_pi.mpr
  rintro ((k | k) | k)
  · exact contDiffAt_pi.mp contDiffAt_id k
  · exact contDiffAt_pi.mp (H.smooth x (Metric.ball_subset_closedBall hx) 2) k
  · exact contDiffAt_const

theorem frozen_single (v : I → ℝ) {x : I → ℝ} (hx : x ∈ Metric.ball a (margin B)) (j : I) :
    fderiv ℝ (H.frozen v) x (Pi.single j 1) = value (H.liftField j) (H.frozen v x) := by
  have hf := (H.frozen_smooth v hx).differentiableAt (by norm_num)
  funext u
  have h := DFunLike.congr_fun (fderiv_apply hf u) (Pi.single j 1)
  change fderiv ℝ (fun z => H.frozen v z u) x (Pi.single j 1) = fderiv ℝ (H.frozen v) x (Pi.single j 1) u at h
  rw [← h]
  rcases u with (k | k) | k
  · change fderiv ℝ (fun z => z k) x (Pi.single j 1) = _
    rw [(hasFDerivAt_apply (𝕜 := ℝ) k x).fderiv]
    simp [Pi.single_apply, value, liftField, eq_comm]
  · change fderiv ℝ (fun z => H.val z k) x (Pi.single j 1) = _
    rw [H.deriv x (Metric.ball_subset_closedBall hx), value, liftField, eval_rename]
    rfl
  · simp [frozen, liftField, value]

theorem frozen_speed (s : ℝ) (v : I → ℝ) {x : I → ℝ} (hx : x ∈ Metric.ball a (margin B)) :
    fderiv ℝ (H.frozen v) x (s • v) = value (H.speed s) (H.frozen v x) := by
  have he : v = ∑ j, v j • Pi.single j 1 := by
    simp only [← Pi.single_smul, smul_eq_mul, mul_one, Finset.univ_sum_single]
  rw [map_smul]
  conv_lhs => arg 2; arg 2; rw [he]
  rw [map_sum]
  simp only [map_smul, H.frozen_single v hx]
  funext k
  simp [value, speed, frozen, Finset.sum_apply]

theorem frozen_flat (s : ℝ) (v : I → ℝ) {x : I → ℝ} (hx : x ∈ Metric.ball a (margin B))
    (j : I) (k : Extended I J) :
    bracket (H.liftField j) (H.speed s) k ∈ flatIdeal (H.speed s) (H.frozen v x) :=
  brackets_flat Metric.isOpen_ball (fun _ h => H.frozen_smooth v h)
    (fun _ h => H.frozen_speed s v h) (fun _ h => H.frozen_single v h j) hx k

end
end SharpLN.Ordinary.LocalGraph
