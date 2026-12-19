module

public import PeriodGeometry.Growth
public import PeriodGeometry.Removable

@[expose] public section

/-!
# Holomorphic extension of the regularized rectangular matrix

After radial comparison, take a bound on a compact set disjoint
from all the axes. One additional power of each Euler coordinate
forces convergence to zero on the axes. This yields joint
holomorphy by the diagonal circle argument.
-/

noncomputable section

set_option autoImplicit false

open Set Metric Filter SharpLN.LN SharpPeriods.Exponential
open scoped Topology

namespace SharpPeriods.Boxes.LogSolution

open Cover

variable {n s l r B T N : ℕ} {Y : LogSolution n s l r 16}

private def ringBox (n s : ℕ) : Set (Space n) :=
  closedBall 0 8 ∩ {z | ∀ i, i.val < s → 1 ≤ ‖z i‖}

private theorem compact_ringBox : IsCompact (ringBox n s) := by
  apply IsCompact.inter_right (isCompact_closedBall ..)
  simp only [ofPred_forall]
  exact isClosed_iInter fun i => isClosed_iInter fun _ =>
    isClosed_le continuous_const (continuous_apply i).norm

private theorem outer {z : Space n} (hz : z ∈ polydisc n 8) : z ∈ polydisc n 16 :=
  fun i => (hz i).trans (by norm_num)

private theorem on_ringBox (Y : LogSolution n s l r 16) (N : ℕ) :
    ∃ C : ℝ, ∀ z ∈ ringBox n s, Energy.square (Y.reduced N z) ≤ C := by
  have h (a : Fin l) (b : Fin r) : ContinuousOn (fun z => Y.reduced N z a b) (ringBox n s) := by
    intro z hz
    have hb : z ∈ polydisc n 16 := fun j =>
      ((norm_le_pi_norm z j).trans (mem_closedBall_zero_iff.mp hz.1)).trans_lt (by norm_num)
    have he : z ∈ regular n s := by
      intro j hj h0
      have h := hz.2 j hj
      rw [h0, norm_zero] at h
      linarith
    exact (Y.reduced_analytic N hb he a b).continuousAt.continuousWithinAt
  have hsq : ContinuousOn (fun z => Energy.square (Y.reduced N z)) (ringBox n s) :=
    continuousOn_finsetSum _ (fun a _ => continuousOn_finsetSum _ (fun b _ => (h a b).norm.pow _))
  obtain ⟨C, hC⟩ := compact_ringBox.bddAbove_image hsq
  exact ⟨C, fun z hz => hC (mem_image_of_mem _ hz)⟩

theorem reduced_bound (hY : Y.Bounds B T) (hN : l*B+r*T ≤ N) :
    ∃ C : ℝ, 0 < C ∧ ∀ z ∈ polydisc n 8, ∀ a b, ‖Y.reduced N z a b‖ ≤ C := by
  obtain ⟨C, hC⟩ := on_ringBox Y N
  refine ⟨|C|+1, by positivity, fun z hz a b => ?_⟩
  by_cases he : z ∈ regular n s
  · let w := principal s z
    have he' : proj s w = z := proj_principal he
    have hw : w ∈ domain n s 8 := by simpa [domain, he']
    obtain ⟨w',hw',hs,hb⟩ := push_all hY hN hw
    have hx : proj s w' ∈ ringBox n s := by
      refine ⟨mem_closedBall_zero_iff.mpr ?_, hb⟩
      exact (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i => (hw' i).le
    rw [← Y.reduced_proj N (outer hw), ← Y.reduced_proj N (outer hw'), he'] at hs
    have h := (Energy.square_bound (Y.reduced N z) a b).trans (hs.trans (hC _ hx))
    nlinarith [le_abs_self C, abs_nonneg C]
  · rw [Y.reduced_singular _ he, Matrix.zero_apply, norm_zero]
    positivity

theorem continuous_reduced (hY : Y.Bounds B T) (hN : l*B+r*T ≤ N) (a : Fin l) (b : Fin r) :
    ContinuousOn (fun z => Y.reduced (N+1) z a b) (polydisc n 8) := by
  obtain ⟨C,_,hC⟩ := reduced_bound hY hN
  intro z hz
  by_cases he : z ∈ regular n s
  · exact (Y.reduced_analytic _ (outer hz) he a b).continuousAt.continuousWithinAt
  · change Tendsto _ _ (𝓝 (Y.reduced (N+1) z a b))
    rw [Y.reduced_singular _ he, Matrix.zero_apply]
    have ht : Tendsto (fun y : Space n => ‖pole Y.axes y‖*C) (𝓝[polydisc n 8] z) (𝓝 0) := by
      have h := ((pole_continuous Y.axes).norm.mul_const C).continuousWithinAt (s := polydisc n 8) (x := z)
      simpa only [ContinuousWithinAt, pole_singular Y.axes he, norm_zero, zero_mul] using h
    refine squeeze_zero_norm' ?_ ht
    filter_upwards [self_mem_nhdsWithin] with y hy
    rw [Y.increment, Matrix.smul_apply, norm_smul]
    exact mul_le_mul_of_nonneg_left (hC y hy a b) (norm_nonneg _)

/-- An explicit pole shift suffices even for a rectangular solution. -/
theorem holomorphic_reduced (hY : Y.Bounds B T) (hN : l*B+r*T < N) (a : Fin l) (b : Fin r) :
    AnalyticOnNhd ℂ (fun z => Y.reduced N z a b) (polydisc n 8) := by
  cases N with
  | zero => omega
  | succ N =>
    apply analytic_off_axes disc_open (continuous_reduced hY (by omega) a b)
    exact fun z hz he => Y.reduced_analytic _ (outer hz) (fun i _ => he i) a b

end SharpPeriods.Boxes.LogSolution
