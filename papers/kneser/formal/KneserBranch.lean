import KneserKoenigs
import Short.TilingConvex
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-! # The logarithm of the Koenigs function on the nonreal region -/

noncomputable section
open Set Complex Filter
open scoped Topology
namespace Short.Kneser.History
set_option autoImplicit false

def chart (L z : ℂ) := log (z-L) + correction L z

variable {L z : ℂ} (pt : IsUpperFixed L)

lemma exp_chart (hz : z ≠ L) : exp (chart L z) = koenigs L z := by
  rw [chart,exp_add,exp_log (sub_ne_zero.mpr hz),koenigs]

include pt

lemma displacement (hz : z ∈ region L) : -(Real.pi/2) ≤ (log (z-L)).im ∧
    (log (z-L)).im < 0 := by
  rw [log_im]
  have hr : 0 ≤ (z-L).re := sub_nonneg.mpr hz.1.1
  exact ⟨(abs_le.mp (abs_arg_le_pi_div_two_iff.mpr hr)).1,
    arg_neg_iff.mpr (sub_neg.mpr (pt.im_upper hz.1))⟩

lemma chart_branch {χ : ℂ → ℂ} (h : Linearizes L χ) : Branch L χ (chart L) := by
  refine ⟨fun z hz => ?_,fun z hz => (exp_chart hz.1.2.2.1).trans (h.unique pt hz.2).symm,?_⟩
  · have he : z-L ∈ slitPlane := mem_slitPlane_iff.mpr (.inr (sub_neg.mpr (pt.im_upper hz.1)).ne)
    exact ((analyticAt_id.sub analyticAt_const).clog he).add ((correction_data pt).2 z hz.2)
  · have hh := ((correction_data pt).2 L pt.pos).continuousAt.continuousWithinAt (s := region L)
    simpa only [ContinuousWithinAt,chart,add_sub_cancel_left,correction_zero pt] using hh

private lemma corner_closure : L ∈ closure (region L) := by
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨t,h₁,h₂⟩ := exists_between (lt_min pt.pos hε)
  let u := L - (t:ℂ) * I
  have hr : u.re = L.re := by simp [u]
  have hi : u.im = L.im - t := by simp [u]
  have ht : 0 < u.im := by rw [hi]; exact sub_pos.mpr (h₂.trans_le (min_le_left _ _))
  have hn : ‖u‖ < ‖L‖ := by
    apply (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp only [Complex.sq_norm,normSq_apply,hr]
    nlinarith
  refine ⟨u,⟨pt.tile_subset ⟨hr.ge,hn.trans_eq pt.radius⟩,ht⟩,?_⟩
  simpa [dist_eq_norm,u,abs_of_pos h₁] using h₂.trans_le (min_le_right _ _)

theorem Branch.unique {χ ψ φ : ℂ → ℂ} (h : Branch L χ ψ) (g : Branch L χ φ) :
    EqOn ψ φ (region L) := by
  let f := fun z => |(ψ z-φ z).im|
  have H {z : ℂ} (hz : z ∈ region L) (hf : f z < Real.pi) : ψ z = φ z := by
    have he : exp (ψ z-φ z) = exp 0 := by
      rw [exp_sub,h.value z hz,← g.value z hz,div_self (exp_ne_zero _),exp_zero]
    exact sub_eq_zero.mp (exp_inj_of_neg_pi_lt_of_le_pi (abs_lt.mp hf).1 (abs_lt.mp hf).2.le
      (by simp [Real.pi_pos]) (by simp [Real.pi_pos.le]) he)
  have ht : Tendsto (fun z => ψ z-φ z) (𝓝[region L] L) (𝓝 0) := by
    simpa only [sub_sub_sub_cancel_right,sub_self] using h.normalized.sub g.normalized
  let _ := mem_closure_iff_nhdsWithin_neBot.mp (corner_closure pt)
  have ht' : Tendsto f (𝓝[region L] L) (𝓝 0) := by
    simpa only [f,Function.comp_def,zero_im,abs_zero] using (continuous_im.abs.tendsto 0).comp ht
  obtain ⟨u,hu,hf⟩ := ((eventually_mem_nhdsWithin).and (ht'.eventually_lt_const Real.pi_pos)).exists
  have h₀ : f u = 0 := by simp [f,H hu hf]
  have hconn : IsPreconnected (region L) :=
    (pt.convex.inter ((convex_Ioi (0 : ℝ)).linear_preimage imCLM.toLinearMap)).isPreconnected
  have hc : ContinuousOn f (region L) :=
    (continuous_im.comp_continuousOn (h.analytic.continuousOn.sub g.analytic.continuousOn)).abs
  intro z hz
  apply H hz
  by_contra! he
  obtain ⟨v,hv,he'⟩ := hconn.intermediate_value hu hz hc
    (show Real.pi/2 ∈ Icc (f u) (f z) by constructor <;> linarith [Real.pi_pos])
  have hh := H hv (by linarith [Real.pi_pos])
  simp [f,hh] at he'
  linarith [Real.pi_pos]

end Short.Kneser.History
