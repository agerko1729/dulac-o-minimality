module

public import SharpLN.ResidualBounds

@[expose] public section

/-!
# Local parametrization of a projected fiber (§6)

The projected equation is straightened using a generalized
inverse of the differential. The model has the same
parameter space as the original map, with redundant
parameters projected onto the kernel.
-/

namespace SharpLN.Presentation.RankSlice

open Module Set Filter Function
open scoped Topology

set_option autoImplicit false

noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f : E → F} {a : E}

theorem straighten_projected (hf : ContDiffAt ℝ 1 f a) (h₀ : f a = 0)
    (B : F →L[ℝ] E) (hb : ∀ v, fderiv ℝ f a (B (fderiv ℝ f a v)) = fderiv ℝ f a v) :
    ∃ g : E → E, g 0 = a ∧ ContDiffAt ℝ 1 g 0 ∧
      (∀ V ∈ 𝓝 (0 : E), g '' V ∈ 𝓝 a) ∧
      (∀ᶠ x in 𝓝 0, Surjective (fderiv ℝ g x)) ∧
      (∀ᶠ x in 𝓝 0, fderiv ℝ f a (B (f (g x))) = fderiv ℝ f a x) := by
  let A := fderiv ℝ f a
  change ∀ v, A (B (A v)) = A v at hb
  let H := fun x => B (f x) + (x-a) - B (A (x-a))
  have hH : ContDiffAt ℝ 1 H a :=
    ((B.contDiff.contDiffAt.comp a hf).add (contDiffAt_id.sub contDiffAt_const)).sub
      ((B.comp A).contDiff.contDiffAt.comp a (contDiffAt_id.sub contDiffAt_const))
  let e := ContinuousLinearEquiv.refl ℝ E
  have hd : HasFDerivAt H (e : E →L[ℝ] E) a := by
    have h := ((B.hasFDerivAt.comp a (hf.differentiableAt one_ne_zero).hasFDerivAt).add
      ((hasFDerivAt_id a).sub_const a)).sub
        ((B.comp A).hasFDerivAt.comp a ((hasFDerivAt_id a).sub_const a))
    have he : B.comp A + ContinuousLinearMap.id ℝ E - (B.comp A).comp (ContinuousLinearMap.id ℝ E)
        = (e : E →L[ℝ] E) := by ext; simp [e]
    rw [← he]
    exact h
  let g := hH.localInverse hd one_ne_zero
  have hi := hH.hasStrictFDerivAt' hd one_ne_zero
  have he : H a = 0 := by simp [H,h₀]
  have ha : g 0 = a := he ▸ hi.localInverse_apply_image
  have hg : ContDiffAt ℝ 1 g 0 := he ▸ hH.to_localInverse hd one_ne_zero
  have hh : H ∘ g =ᶠ[𝓝 0] id := he ▸ hi.eventually_right_inverse
  refine ⟨g,ha,hg,fun V hV => ?_,?_,?_⟩
  · filter_upwards [hi.eventually_left_inverse, (he ▸ hH.continuousAt.tendsto).eventually hV] with x hx hv
    exact ⟨H x,hv,hx⟩
  · have ht := ha ▸ hg.continuousAt.tendsto
    filter_upwards [ht.eventually (hH.eventually (by simp)),hg.eventually (by simp),
      hh.eventuallyEq_nhds] with x h₁ h₂ heq
    have hd := ((h₁.differentiableAt one_ne_zero).hasFDerivAt.comp x
      (h₂.differentiableAt one_ne_zero).hasFDerivAt).unique ((hasFDerivAt_id x).congr_of_eventuallyEq heq)
    apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (fderiv ℝ g x).toLinearMap) rfl).mp
    intro u v huv
    have ht (w) : fderiv ℝ H (g x) (fderiv ℝ g x w) = w := DFunLike.congr_fun hd w
    exact (ht u).symm.trans ((congrArg (fderiv ℝ H (g x)) huv).trans (ht v))
  · filter_upwards [hh] with x hx
    change H (g x) = x at hx
    simpa only [H,map_sub,map_add,hb,add_sub_cancel_right] using congrArg A hx

end

end SharpLN.Presentation.RankSlice
