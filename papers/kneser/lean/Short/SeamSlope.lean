import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Tactic.Linarith

/-! Subtracting the analytic density at the moving pole removes its
singularity, even if the density is only continuous at the endpoints. -/

noncomputable section
namespace Short.Kneser.Seam
open Set Metric Filter Complex MeasureTheory
open scoped Topology Interval
set_option autoImplicit false

theorem slope_swap (f : ℂ → ℂ) (x y : ℂ) : dslope f x y = dslope f y x := by
  rcases eq_or_ne x y with rfl | h
  · rfl
  rw [dslope_of_ne _ h, dslope_of_ne _ h.symm, slope_comm]

theorem diff_dslope {f : ℂ → ℂ} {w : ℂ} (hf : AnalyticAt ℂ f w) (x : ℂ) :
    DifferentiableAt ℂ (dslope f x) w := by
  rcases eq_or_ne w x with rfl | h
  · let U := {y | AnalyticAt ℂ f y}
    have hU : U ∈ 𝓝 w := (isOpen_analyticAt ℂ f).mem_nhds hf
    have ha : DifferentiableOn ℂ f U :=
      fun _ hy ↦ (show AnalyticAt ℂ f _ from hy).differentiableAt.differentiableWithinAt
    exact ((differentiableOn_dslope hU).mpr ha).differentiableAt hU
  · exact (differentiableAt_dslope_of_ne h).mpr hf.differentiableAt

theorem dslope_deriv {f : ℂ → ℂ} {w : ℂ} (hf : AnalyticAt ℂ f w) (x : ℂ) :
    deriv (dslope f x) w = dslope (dslope f w) w x := by
  rcases eq_or_ne w x with rfl | h
  · rw [dslope_same]
  have hd := ((hasDerivAt_id w).sub_const x).fun_mul (diff_dslope hf x).hasDerivAt
  have he : (fun y ↦ (id y - x) * dslope f x y) = (fun y ↦ f y - f x) :=
    funext fun y ↦ sub_smul_dslope f x y
  rw [he] at hd
  have h₁ := hd.unique (hf.differentiableAt.hasDerivAt.sub_const (f x))
  have h₂ := sub_smul_dslope (dslope f w) w x
  rw [smul_eq_mul, dslope_same, slope_swap f w x] at h₂
  simp only [one_mul, id_eq] at h₁
  apply mul_left_cancel₀ (sub_ne_zero.mpr h)
  linear_combination h₁ + h₂

theorem dslope_path {u : ℝ → ℂ} (hu : Continuous u) {f : ℂ → ℂ} {s : Set ℝ}
    (hf : ContinuousOn (fun t ↦ f (u t)) s) {w : ℂ} (hw : DifferentiableAt ℂ f w) :
    ContinuousOn (fun t ↦ dslope f w (u t)) s := by
  intro t ht
  rcases eq_or_ne (u t) w with he | he
  · exact ((continuousAt_dslope_same.mpr hw).comp_of_eq hu.continuousAt he).continuousWithinAt
  · have hc : ContinuousWithinAt (fun t ↦ slope f w (u t)) s t :=
      (((hu.continuousWithinAt.sub continuousWithinAt_const).inv₀ (sub_ne_zero.mpr he)).smul
        ((hf t ht).sub continuousWithinAt_const))
    apply hc.congr_of_eventuallyEq _ (dslope_of_ne _ he)
    filter_upwards [(hu.continuousAt.eventually_ne he).filter_mono nhdsWithin_le_nhds] with y hy
    exact dslope_of_ne _ hy

variable {u : ℝ → ℂ} {f : ℂ → ℂ} {a b : ℝ} {w : ℂ}

theorem dslope_near_bound (hf : ContinuousOn (fun t ↦ f (u t)) (uIcc a b))
    (hw : AnalyticAt ℂ f w) :
    ∃ r : ℝ, 0 < r ∧ ∃ C : ℝ, (∀ z ∈ ball w r, AnalyticAt ℂ f z) ∧
      ∀ z ∈ ball w r, ∀ t ∈ uIcc a b, ‖dslope f (u t) z‖ ≤ C := by
  obtain ⟨K,s,hs,hl⟩ := (show ContDiffAt ℂ 1 f w from hw.contDiffAt).exists_lipschitzOnWith
  obtain ⟨R,hR,hsub⟩ := Metric.mem_nhds_iff.mp (inter_mem hs ((isOpen_analyticAt ℂ f).mem_nhds hw))
  have hLip : LipschitzOnWith K f (ball w R) := hl.mono (fun _ hx ↦ (hsub hx).1)
  have han : AnalyticOnNhd ℂ f (ball w R) := fun z hz ↦ (hsub hz).2
  obtain ⟨M,hM⟩ := isCompact_uIcc.exists_bound_of_continuousOn hf
  obtain ⟨N,hN⟩ := (isCompact_closedBall w (R/2)).exists_bound_of_continuousOn
    (han.continuousOn.mono (closedBall_subset_ball (half_lt_self hR)))
  refine ⟨R/2, half_pos hR, max (K:ℝ) ((N+M)/(R/2)),
    han.mono (ball_subset_ball (half_le_self hR.le)), ?_⟩
  intro z hz t ht
  have hz' : z ∈ ball w R := ball_subset_ball (half_le_self hR.le) hz
  rcases eq_or_ne z (u t) with he | he
  · rw [← he, dslope_same]
    exact (norm_deriv_le_of_lipschitzOn (isOpen_ball.mem_nhds hz') hLip).trans (le_max_left _ _)
  rw [dslope_of_ne _ he, slope, vsub_eq_sub, norm_smul, norm_inv, inv_mul_eq_div]
  by_cases h : u t ∈ ball w R
  · apply le_trans _ (le_max_left _ _)
    rw [div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr he))]
    simpa only [dist_eq_norm] using hLip.dist_le_mul z hz' (u t) h
  · apply le_trans _ (le_max_right _ _)
    have h₁ : ‖f z - f (u t)‖ ≤ N + M :=
      (norm_sub_le _ _).trans (add_le_add (hN z (ball_subset_closedBall hz)) (hM t ht))
    have h₂ : R/2 ≤ ‖z-u t‖ := by
      rw [mem_ball, not_lt] at h
      rw [← dist_eq_norm, dist_comm z (u t)]
      linarith [dist_triangle (u t) z w, mem_ball.mp hz]
    exact div_le_div₀ ((norm_nonneg _).trans h₁) h₁ (half_pos hR) h₂

theorem dslope_integral_diff (hu : Continuous u)
    (hf : ContinuousOn (fun t ↦ f (u t)) (uIcc a b)) (hw : AnalyticAt ℂ f w) :
    DifferentiableAt ℂ (fun z ↦ ∫ t in a..b, dslope f (u t) z) w := by
  obtain ⟨R,hR,C,hA,hC⟩ := dslope_near_bound hf hw
  have hc {z : ℂ} (hz : AnalyticAt ℂ f z) :
      IntervalIntegrable (fun t ↦ dslope f (u t) z) volume a b := by
    simp_rw [slope_swap f _ z]
    exact (dslope_path hu hf hz.differentiableAt).intervalIntegrable
  have hd : IntervalIntegrable (fun t ↦ deriv (dslope f (u t)) w) volume a b := by
    simp_rw [dslope_deriv hw]
    exact (dslope_path hu (dslope_path hu hf hw.differentiableAt)
      (diff_dslope hw w)).intervalIntegrable
  have hb {z : ℂ} (hz : z ∈ ball w (R/2)) : closedBall z (R/2) ⊆ ball w R := by
    intro y hy
    exact mem_ball.mpr (by linarith [mem_ball.mp hz, mem_closedBall.mp hy, dist_triangle y z w])
  have he := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun z t ↦ dslope f (u t) z) (F' := fun z t ↦ deriv (dslope f (u t)) z)
    (bound := fun _ ↦ C / (R/2)) (ball_mem_nhds w (half_pos hR))
    (by filter_upwards [ball_mem_nhds w hR] with z hz
        exact (hc (hA z hz)).aestronglyMeasurable_restrict_uIoc)
    (hc hw) hd.aestronglyMeasurable_restrict_uIoc
    (by
      refine Eventually.of_forall fun t ht z hz ↦ ?_
      have hd' : DifferentiableOn ℂ (dslope f (u t)) (ball w R) :=
        fun y hy ↦ (diff_dslope (hA y hy) (u t)).differentiableWithinAt
      exact norm_deriv_le_of_forall_mem_sphere_norm_le (half_pos hR)
        (hd'.mono (closure_ball_subset_closedBall.trans (hb hz))).diffContOnCl
        (fun y hy ↦ hC y (hb hz (sphere_subset_closedBall hy)) t (uIoc_subset_uIcc ht)))
    intervalIntegrable_const
    (Eventually.of_forall fun t _ z hz ↦
      (diff_dslope (hA z (ball_subset_ball (half_le_self hR.le) hz)) (u t)).hasDerivAt)
  exact he.2.differentiableAt

theorem dslope_integral_an (hu : Continuous u)
    (hf : ContinuousOn (fun t ↦ f (u t)) (uIcc a b)) (hw : AnalyticAt ℂ f w) :
    AnalyticAt ℂ (fun z ↦ ∫ t in a..b, dslope f (u t) z) w := by
  have hd : DifferentiableOn ℂ (fun z ↦ ∫ t in a..b, dslope f (u t) z)
      {z | AnalyticAt ℂ f z} :=
    fun _ hz ↦ (dslope_integral_diff hu hf hz).differentiableWithinAt
  exact hd.analyticOnNhd (isOpen_analyticAt ℂ f) w hw

end Short.Kneser.Seam
