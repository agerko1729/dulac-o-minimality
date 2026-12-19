module

public import SharpLN.FrontierDimension
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Straightening fibers at a point of locally maximal differential rank

In inverse coordinates the kernels of the differential are constant.
No choice of independent minors is needed.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN.Presentation.RankSlice

open Module Set Filter Function
open scoped Topology

noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

omit [FiniteDimensional ℝ E] in
theorem partial_inverse (A : E →L[ℝ] F) :
    ∃ B : F →L[ℝ] E, ∀ v, A (B (A v)) = A v := by
  obtain ⟨q, hq⟩ := A.range.subtype.exists_leftInverse_of_injective (by simp)
  obtain ⟨s, hs⟩ := A.toLinearMap.rangeRestrict.exists_rightInverse_of_surjective (by simp)
  refine ⟨LinearMap.toContinuousLinearMap (s.comp q), fun v => ?_⟩
  have hq' := DFunLike.congr_fun hq (A.toLinearMap.rangeRestrict v)
  have hs' := DFunLike.congr_fun hs (A.toLinearMap.rangeRestrict v)
  exact (congrArg (fun t => A (s t)) hq').trans (congrArg Subtype.val hs')

variable {f : E → F} {a : E}

theorem straighten (hf : ContDiffAt ℝ 1 f a)
    (hr : ∀ᶠ x in 𝓝 a, finrank ℝ (fderiv ℝ f x).range ≤ finrank ℝ (fderiv ℝ f a).range) :
    ∃ g : E → E, g 0 = a ∧ HasFDerivAt g (ContinuousLinearMap.id ℝ E) 0 ∧
      ContDiffAt ℝ 1 g 0 ∧ (∀ V ∈ 𝓝 (0 : E), g '' V ∈ 𝓝 a) ∧
      ∀ᶠ x in 𝓝 0, (fderiv ℝ (f ∘ g) x).ker = (fderiv ℝ f a).ker := by
  let A := fderiv ℝ f a
  obtain ⟨B, hb⟩ := partial_inverse A
  let H := fun x => B (f x - f a) + (x-a) - B (A (x-a))
  have hH : ContDiffAt ℝ 1 H a :=
    ((B.contDiff.contDiffAt.comp a (hf.sub contDiffAt_const)).add
      (contDiffAt_id.sub contDiffAt_const)).sub
        ((B.comp A).contDiff.contDiffAt.comp a (contDiffAt_id.sub contDiffAt_const))
  let e := ContinuousLinearEquiv.refl ℝ E
  have hd : HasFDerivAt H (e : E →L[ℝ] E) a := by
    have h := ((B.hasFDerivAt.comp a ((hf.differentiableAt one_ne_zero).hasFDerivAt.sub_const (f a))).add
      ((hasFDerivAt_id a).sub_const a)).sub
        ((B.comp A).hasFDerivAt.comp a ((hasFDerivAt_id a).sub_const a))
    have he : B.comp A + ContinuousLinearMap.id ℝ E - (B.comp A).comp (ContinuousLinearMap.id ℝ E)
        = (e : E →L[ℝ] E) := by ext; simp [e]
    rw [← he]
    exact h
  let g := hH.localInverse hd one_ne_zero
  have hi := hH.hasStrictFDerivAt' hd one_ne_zero
  have he : H a = 0 := by simp [H]
  have h₀ : g 0 = a := he ▸ hi.localInverse_apply_image
  have hg : ContDiffAt ℝ 1 g 0 := he ▸ hH.to_localInverse hd one_ne_zero
  have hh : H ∘ g =ᶠ[𝓝 0] id := he ▸ hi.eventually_right_inverse
  have hgd : HasFDerivAt g (ContinuousLinearMap.id ℝ E) 0 := by
    have h := ((h₀.symm ▸ hd).comp 0 (hg.differentiableAt one_ne_zero).hasFDerivAt).unique
      ((hasFDerivAt_id 0).congr_of_eventuallyEq hh)
    exact h ▸ (hg.differentiableAt one_ne_zero).hasFDerivAt
  refine ⟨g, h₀, hgd, hg, fun V hV => ?_, ?_⟩
  · filter_upwards [hi.eventually_left_inverse, (he ▸ hH.continuousAt.tendsto).eventually hV] with x hx hv
    exact ⟨H x, hv, hx⟩
  have heq : (fun x => (A.comp B) ((f ∘ g) x - f a)) =ᶠ[𝓝 0] A := by
    filter_upwards [hh] with x hx
    change H (g x) = x at hx
    simpa only [H, map_sub, map_add, hb, add_sub_cancel_right, ContinuousLinearMap.comp_apply, comp_apply]
      using congrArg A hx
  have ht := h₀ ▸ hg.continuousAt.tendsto
  filter_upwards [ht.eventually hr, ht.eventually (hf.eventually (by simp)),
    hg.eventually (by simp), heq.eventuallyEq_nhds] with x hrx hfx hgx hEq
  have h := (hfx.differentiableAt one_ne_zero).hasFDerivAt.comp x (hgx.differentiableAt one_ne_zero).hasFDerivAt
  have ha := ((A.comp B).hasFDerivAt.comp x (h.sub_const (f a))).unique
    (A.hasFDerivAt.congr_of_eventuallyEq hEq)
  rw [← h.fderiv] at ha
  have hk : (fderiv ℝ (f ∘ g) x).ker ≤ A.ker := by
    intro v hv
    change fderiv ℝ (f ∘ g) x v = 0 at hv
    change A v = 0
    rw [← ha, ContinuousLinearMap.comp_apply, hv, map_zero]
  apply Submodule.eq_of_le_of_finrank_le hk
  have hl : (fderiv ℝ (f ∘ g) x).range ≤ (fderiv ℝ f (g x)).range := by
    rw [h.fderiv]
    rintro _ ⟨v, rfl⟩
    exact ⟨_, rfl⟩
  have h₁ := (Submodule.finrank_mono hl).trans hrx
  have h₂ := (fderiv ℝ (f ∘ g) x).toLinearMap.finrank_range_add_finrank_ker
  have h₃ := A.toLinearMap.finrank_range_add_finrank_ker
  change finrank ℝ (fderiv ℝ (f ∘ g) x).range ≤ finrank ℝ A.range at h₁
  omega

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem same_line {U : Set E} (hc : Convex ℝ U) {x y : E} (hx : x ∈ U) (hy : y ∈ U)
    (hf : ∀ z ∈ U, DifferentiableAt ℝ f z ∧ fderiv ℝ f z (y-x) = 0) : f y = f x := by
  let g := fun t : ℝ => x + t • (y-x)
  have h (t : ℝ) (ht : t ∈ Icc 0 1) : HasDerivWithinAt (f ∘ g) 0 (Icc 0 1) t := by
    obtain ⟨hd, he⟩ := hf (g t) (hc.add_smul_sub_mem hx hy ht)
    have ht' : HasDerivAt g (y-x) t := by
      simpa [g] using ((hasDerivAt_id t).smul_const (y-x)).const_add x
    rw [← he]
    exact (hd.hasFDerivAt.comp_hasDerivAt _ ht').hasDerivWithinAt
  have he := norm_image_sub_le_of_norm_deriv_le_segment_01' h (C := 0) (by simp)
  simpa [g, sub_eq_zero] using he

theorem dimension_near (hf : ContDiffAt ℝ 1 f a)
    (hr : ∀ᶠ x in 𝓝 a, finrank ℝ (fderiv ℝ f x).range ≤ finrank ℝ (fderiv ℝ f a).range) :
    ∃ V ∈ 𝓝 a, dimH (f '' V) ≤ finrank ℝ (fderiv ℝ f a).range := by
  let A := fderiv ℝ f a
  obtain ⟨B, hB⟩ := partial_inverse A
  obtain ⟨g, he, _, hg, hb, hk⟩ := straighten hf hr
  let F := f ∘ g
  have hF : ContDiffAt ℝ 1 F 0 := (he.symm ▸ hf).comp 0 hg
  obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.mp (hk.and (hF.eventually (by simp)))
  let U := Metric.ball (0 : E) r
  let V := U ∩ (B.comp A) ⁻¹' U
  have hu := Metric.ball_mem_nhds (0 : E) hr
  have hv : V ∈ 𝓝 0 := inter_mem hu ((B.comp A).continuous.continuousAt (by rwa [map_zero]))
  let L := B.comp A.range.subtypeL
  refine ⟨g '' V, hb _ hv, ?_⟩
  have hcov : f '' g '' V ⊆ (F ∘ L) '' (L ⁻¹' U) := by
    rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    refine ⟨⟨A y, ⟨y, rfl⟩⟩, hy.2, same_line (f := F) (convex_ball _ _) hy.1 hy.2 ?_⟩
    intro z hz
    refine ⟨(h hz).2.differentiableAt one_ne_zero, ?_⟩
    change B (A y) - y ∈ (fderiv ℝ F z).ker
    rw [(h hz).1]
    change A (B (A y) - y) = 0
    rw [map_sub, hB, sub_self]
  have hd : DifferentiableOn ℝ (F ∘ L) (L ⁻¹' U) :=
    fun y hy => (((h hy).2.differentiableAt one_ne_zero).comp y L.differentiableAt).differentiableWithinAt
  refine ((dimH_mono hcov).trans (hd.dimH_image_le.trans (dimH_mono (subset_univ _)))).trans_eq ?_
  exact Real.dimH_univ_eq_finrank _

end

end SharpLN.Presentation.RankSlice
