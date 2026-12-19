module

public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

@[expose] public section

/-!
# Integrating the translate of a power series

An extra complex scalar multiplying the translation parameter
lets each term remain homogeneous. We can then integrate the
continuous multilinear maps of a single power series with a
uniform estimate for their norms.
-/

noncomputable section

set_option autoImplicit false

open Metric Set MeasureTheory
open scoped NNReal ENNReal

namespace SharpPeriods.SeriesIntegral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {k : ℕ}
variable {μ : Measure ℝ} [IsFiniteMeasure μ] {u : ℝ → E}

private def lift (x : E) : E × ℂ →L[ℂ] E :=
  ContinuousLinearMap.fst ℂ E ℂ + (ContinuousLinearMap.snd ℂ E ℂ).smulRight x

private theorem lift_apply (x : E) (v : E × ℂ) : lift x v = v.1 + v.2 • x := rfl

private theorem lift_bound {x : E} (hx : ‖x‖ ≤ 1) (v : E × ℂ) : ‖lift x v‖ ≤ 2*‖v‖ := by
  rw [lift_apply]
  refine (norm_add_le ..).trans ?_
  rw [norm_smul]
  have h : ‖v.2‖*‖x‖ ≤ ‖v.2‖ := mul_le_of_le_one_right (norm_nonneg _) hx
  linarith [norm_fst_le v, norm_snd_le v]

local notation "M" => ContinuousMultilinearMap ℂ (fun _ : Fin k => E) ℂ

private def pull (p : M) (x : E) := p.compContinuousLinearMap (fun _ => lift x)

private theorem pull_bound (p : M) {x : E} (hx : ‖x‖ ≤ 1) (v : Fin k → E × ℂ) :
    ‖pull p x v‖ ≤ (‖p‖*2^k)*∏ i, ‖v i‖ := by
  refine (p.le_opNorm (fun i => lift x (v i))).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have h := Finset.prod_le_prod₀ (s := Finset.univ) (fun i _ => norm_nonneg (lift x (v i)))
    (fun i _ => lift_bound hx (v i))
  simpa only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin] using h

private theorem pull_cont (hu : Continuous u) (p : M) (v : Fin k → E × ℂ) :
    Continuous (fun t => pull p (u t) v) :=
  p.cont.comp (continuous_pi fun _ => continuous_const.add (continuous_const.smul hu))

private theorem pull_int (hu : Continuous u) (hb : ∀ᵐ t ∂μ, ‖u t‖ ≤ 1) (p : M) (v : Fin k → E × ℂ) :
    Integrable (fun t => pull p (u t) v) μ :=
  Integrable.of_bound (pull_cont hu p v).aestronglyMeasurable _ (hb.mono fun _ h => pull_bound p h v)

private theorem int_bound (hb : ∀ᵐ t ∂μ, ‖u t‖ ≤ 1) (p : M) (v : Fin k → E × ℂ) :
    ‖∫ t, pull p (u t) v ∂μ‖ ≤ (μ.real univ*‖p‖*2^k)* ∏ i, ‖v i‖ := by
  exact (norm_integral_le_of_norm_le_const (hb.mono fun _ h => pull_bound p h v)).trans_eq (by ring)

private def term (hu : Continuous u) (hb : ∀ᵐ t ∂μ, ‖u t‖ ≤ 1) (p : M) :
    ContinuousMultilinearMap ℂ (fun _ : Fin k => E × ℂ) ℂ :=
  MultilinearMap.mkContinuous {
    toFun v := ∫ t, pull p (u t) v ∂μ
    map_update_add' v i x y := by
      simp_rw [ContinuousMultilinearMap.map_update_add]
      exact integral_add (pull_int hu hb p _) (pull_int hu hb p _)
    map_update_smul' v i c x := by
      simp_rw [ContinuousMultilinearMap.map_update_smul]
      exact integral_smul c _
  } _ (int_bound hb p)

private theorem term_norm (hu : Continuous u) (hb : ∀ᵐ t ∂μ, ‖u t‖ ≤ 1) (p : M) :
    ‖term hu hb p‖ ≤ μ.real univ*‖p‖*2^k :=
  ContinuousMultilinearMap.opNorm_le_bound (by positivity) (int_bound hb p)

set_option maxHeartbeats 1200000 in
/-- A translate with normalized displacement has an integral
analytic in all the affine parameters on half the original ball. -/
theorem analytic_of_series (hu : Continuous u) (hb : ∀ᵐ t ∂μ, ‖u t‖ ≤ 1)
    {f : E → ℂ} {p : FormalMultilinearSeries ℂ E ℂ} {x : E} {R : ℝ≥0∞}
    (hf : HasFPowerSeriesOnBall f p x R) {r : ℝ≥0} (hr : 0 < r) (hR : ↑(2*r) < R)
    {w : E × ℂ} (hw : ‖w‖ < r) :
    AnalyticAt ℂ (fun v : E × ℂ => ∫ t, f (x + (v.1 + v.2 • u t)) ∂μ) w := by
  let q : FormalMultilinearSeries ℂ (E × ℂ) ℂ := fun k => term hu hb (p k)
  let b := fun k => ‖p k‖ * (2*(r : ℝ))^k
  have hs : Summable b := p.summable_norm_mul_pow (hR.trans_le hf.r_le)
  have hq : ↑r ≤ q.radius := by
    apply q.le_radius_of_summable_norm
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_) (hs.mul_left (μ.real univ))
    have h := mul_le_mul_of_nonneg_right (term_norm hu hb (p k)) (show 0 ≤ (r : ℝ)^k by positivity)
    simpa only [q,b,mul_pow,mul_assoc] using h
  have he : HasFPowerSeriesOnBall (fun v : E × ℂ => ∫ t, f (x + (v.1 + v.2 • u t)) ∂μ) q 0 ↑r := by
    refine ⟨hq, by exact_mod_cast hr, ?_⟩
    intro y hy
    rw [eball_coe, mem_ball_zero_iff] at hy
    simp only [zero_add]
    change HasSum (fun k => ∫ t, pull (p k) (u t) (fun _ => y) ∂μ) _
    apply hasSum_integral_of_dominated_convergence (fun k _ => b k)
    · exact fun k => (pull_cont hu ..).aestronglyMeasurable
    · intro k
      filter_upwards [hb] with t ht
      refine (pull_bound (p k) ht _).trans ?_
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, b, mul_pow, mul_assoc]
      gcongr
    · exact Filter.Eventually.of_forall fun _ => hs
    · exact integrable_const _
    · filter_upwards [hb] with t ht
      apply hf.hasSum
      apply eball_subset_eball hR.le
      rw [eball_coe, mem_ball_zero_iff]
      exact (lift_bound ht y).trans_lt (mul_lt_mul_of_pos_left hy (by norm_num))
  apply he.analyticAt_of_mem
  rwa [eball_coe, mem_ball_zero_iff]

end SharpPeriods.SeriesIntegral
