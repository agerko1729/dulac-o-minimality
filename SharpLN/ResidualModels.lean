module

public import SharpLN.ResidualBounds
public import SharpLN.ProjectedRange

@[expose] public section

/-!
# Preserving a residual under a rank-controlled cut (§6)

The model map agrees with the differential up to a multiple
of the residual. Constancy of the model rank near a zero
allows one to straighten only a surjective part of the
equations and recover the rest by a differential inequality.
-/

namespace SharpLN.Presentation.RankSlice

open Module Set Filter Function
open scoped Topology

set_option autoImplicit false

noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {f : E → F} {a : E}

/-- A field of approximate differentials of locally maximal
rank, with a uniform linear error in the residual. -/
structure Model (f : E → F) (a : E) where
  T : E → E →L[ℝ] F
  M : ℝ
  pos : 0 ≤ M
  continuous : ContinuousAt T a
  eq : T a = fderiv ℝ f a
  error : ∀ᶠ x in 𝓝 a, ‖fderiv ℝ f x - T x‖ ≤ M*‖f x‖
  rank : ∀ᶠ x in 𝓝 a, finrank ℝ (T x).range ≤ finrank ℝ (T a).range

omit [FiniteDimensional ℝ E] in
theorem Model.restricted (d : Model f a) (B : F →L[ℝ] E)
    (hb : ∀ v, fderiv ℝ f a (B (fderiv ℝ f a v)) = fderiv ℝ f a v) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ x in 𝓝 a, ∀ v,
      fderiv ℝ f a (B (fderiv ℝ f x v)) = 0 → ‖fderiv ℝ f x v‖ ≤ M*‖f x‖*‖v‖ := by
  let A := fderiv ℝ f a
  let P := A.comp B
  have ht : Tendsto d.T (𝓝 a) (𝓝 A) := (show d.T a = A from d.eq) ▸ d.continuous.tendsto
  have hc := ht.eventually (controls_range A B hb)
  have hd := d.pos
  refine ⟨(4*‖P‖+1)*d.M,by positivity,?_⟩
  filter_upwards [d.rank,d.error,hc] with x hr he hc v hv
  rw [d.eq] at hr
  let u := fderiv ℝ f x v
  let w := d.T x v
  have h₁ : ‖u-w‖ ≤ d.M*‖f x‖*‖v‖ := ((fderiv ℝ f x - d.T x).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right he (norm_nonneg _))
  have h₂ : ‖w‖ ≤ 4*‖P w‖ := hc hr v
  have h₃ : ‖P w‖ ≤ ‖P‖*(d.M*‖f x‖*‖v‖) := by
    have H := (P.le_opNorm (u-w)).trans (mul_le_mul_of_nonneg_left h₁ (norm_nonneg P))
    rwa [map_sub,show P u = 0 from hv,zero_sub,norm_neg] at H
  change ‖u‖ ≤ _
  nlinarith only [norm_sub_norm_le u w,h₁,h₂,h₃]

theorem Model.along (d : Model f a) (hf : ContDiffAt ℝ 1 f a) (h₀ : f a = 0)
    (B : F →L[ℝ] E) (hb : ∀ v, fderiv ℝ f a (B (fderiv ℝ f a v)) = fderiv ℝ f a v)
    {u : E → E} (hu : ContDiffAt ℝ 1 u 0) (hu₀ : u 0 = a)
    (hz : ∀ᶠ x in 𝓝 0, fderiv ℝ f a (B (f (u x))) = 0) :
    ∀ᶠ x in 𝓝 0, f (u x) = 0 := by
  let P := (fderiv ℝ f a).comp B
  have hz' : P ∘ (f ∘ u) =ᶠ[𝓝 0] fun _ => 0 := hz
  obtain ⟨M,hM,hd⟩ := d.restricted B hb
  let N := ‖fderiv ℝ u 0‖+1
  have hN : 0 ≤ N := by unfold N; positivity
  have hnorm : ∀ᶠ x in 𝓝 0, ‖fderiv ℝ u x‖ < N :=
    (hu.continuousAt_fderiv one_ne_zero).norm.eventually_lt continuousAt_const (by unfold N; linarith)
  have ht := hu₀ ▸ hu.continuousAt.tendsto
  apply vanishes (f := f ∘ u) (mul_nonneg hM hN) (by rw [comp_apply,hu₀,h₀])
  filter_upwards [ht.eventually hd,ht.eventually (hf.eventually (by simp)),hu.eventually (by simp),
    hnorm,hz'.eventuallyEq_nhds] with x hd hfx hux hn he
  have hh := (hfx.differentiableAt one_ne_zero).hasFDerivAt.comp x
    (hux.differentiableAt one_ne_zero).hasFDerivAt
  have hP := (P.hasFDerivAt.comp x hh).unique ((hasFDerivAt_const (0 : F) x).congr_of_eventuallyEq he)
  refine ⟨hh.differentiableAt,?_⟩
  rw [hh.fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun v => ?_)
  have hv := hd (fderiv ℝ u x v) (DFunLike.congr_fun hP v)
  have hw := ((fderiv ℝ u x).le_opNorm v).trans (mul_le_mul_of_nonneg_right hn.le (norm_nonneg v))
  exact (hv.trans (mul_le_mul_of_nonneg_left hw (by positivity))).trans_eq (by simp only [comp_apply]; ring)

end

end SharpLN.Presentation.RankSlice
