module

public import SharpLN.RayExit
public import Mathlib.Analysis.Complex.OpenMapping
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations

@[expose] public section

/-!
# Holomorphic parameters on the omitted-row curve

Any complex scalar observable whose derivative is injective on
the omitted-row kernel can serve as a local parameter. This
includes an ordinary coordinate or its scaled reciprocal.
-/

namespace SharpLN.Annular.Curve

open Set Function Filter Ray
open scoped Topology

noncomputable section

set_option autoImplicit false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  (F : V ι → V ι) (i : ι) (f : V ι → ℂ)

def locus : Set (V ι) := {x | ∀ j ≠ i, F x j = 0}

def Pivot (x : V ι) : Prop :=
  ∀ v, fderiv ℂ f x v = 0 → (∀ j ≠ i, fderiv ℂ F x v j = 0) → v = 0

private def frame (x : V ι) := update (F x) i (f x)

variable {F i f} {x : V ι}

omit [Fintype ι] in
private theorem frame_eq (hx : x ∈ locus F i) : frame F i f x = Pi.single i (f x) := by
  funext j
  by_cases h : j = i
  · simp [frame, h]
  · simpa [frame, h] using hx j h

private theorem frame_smooth (hF : ContDiffAt ℂ 1 F x) (hf : ContDiffAt ℂ 1 f x) :
    ContDiffAt ℂ 1 (frame F i f) x := by
  apply contDiffAt_pi.mpr
  intro j
  by_cases h : j = i
  · simpa [frame, h] using hf
  · simpa [frame, h] using contDiffAt_pi.mp hF j

private theorem frame_inj (hF : ContDiffAt ℂ 1 F x) (hf : ContDiffAt ℂ 1 f x)
    (hp : Pivot F i f x) : Injective (fderiv ℂ (frame F i f) x) := by
  have hc := (frame_smooth (i := i) hF hf).differentiableAt one_ne_zero
  change Injective (fderiv ℂ (frame F i f) x).toLinearMap
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro v hv
  change fderiv ℂ (frame F i f) x v = 0 at hv
  have he (j : ι) : fderiv ℂ (fun y => frame F i f y j) x v = 0 := by
    rw [fderiv_apply hc, ContinuousLinearMap.comp_apply, hv, map_zero]
  apply hp
  · simpa [frame] using he i
  · intro j hj
    have hg := he j
    simp only [frame, update_of_ne hj] at hg
    rw [fderiv_apply (hF.differentiableAt one_ne_zero)] at hg
    exact hg

theorem Pivot.eventually (hp : Pivot F i f x) (hF : ContDiffAt ℂ 1 F x) (hf : ContDiffAt ℂ 1 f x) :
    ∀ᶠ y in 𝓝 x, Pivot F i f y := by
  have h := frame_smooth (i := i) hF hf
  have he : ∀ᶠ y in 𝓝 x, Injective (fderiv ℂ (frame F i f) y) :=
    (h.continuousAt_fderiv one_ne_zero).preimage_mem_nhds
      (ContinuousLinearMap.isOpen_injective.mem_nhds (frame_inj hF hf hp))
  filter_upwards [he, h.eventually (by simp), hF.eventually (by simp)] with y hi hc hy v hv hD
  apply hi
  rw [map_zero]
  funext j
  have hz := DFunLike.congr_fun (fderiv_apply (hc.differentiableAt one_ne_zero) j) v
  change fderiv ℂ (fun z => frame F i f z j) y v = fderiv ℂ (frame F i f) y v j at hz
  rw [← hz]
  by_cases hj : j = i
  · simpa [frame, hj] using hv
  · simp only [frame, update_of_ne hj, fderiv_apply (hy.differentiableAt one_ne_zero)]
    exact hD j hj

theorem germ (hx : x ∈ locus F i) (hF : ContDiffAt ℂ 1 F x) (hf : ContDiffAt ℂ 1 f x)
    (hp : Pivot F i f x) :
    ∃ ψ : ℂ → V ι, ψ (f x) = x ∧ AnalyticAt ℂ ψ (f x) ∧
      (∀ᶠ t in 𝓝 (f x), f (ψ t) = t ∧ ψ t ∈ locus F i) ∧
      (∀ᶠ y in 𝓝 x, y ∈ locus F i → ψ (f y) = y) := by
  have hc := frame_smooth (i := i) hF hf
  have hi := frame_inj hF hf hp
  let e := ContinuousLinearEquiv.ofBijective (fderiv ℂ (frame F i f) x)
    (LinearMap.ker_eq_bot.mpr hi) (LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp hi))
  have hd : HasFDerivAt (frame F i f) (e : V ι →L[ℂ] V ι) x :=
    (hc.differentiableAt one_ne_zero).hasFDerivAt
  have hs := hc.hasStrictFDerivAt' hd one_ne_zero
  let g := hc.localInverse hd one_ne_zero
  let q : ℂ → V ι := fun t => Pi.single i t
  have he : frame F i f x = q (f x) := frame_eq hx
  have hq : ContDiffAt ℂ 1 q (f x) := by
    apply contDiffAt_pi.mpr
    intro j
    by_cases h : j = i <;> simp [q, h] <;> fun_prop
  have hg : ContDiffAt ℂ 1 g (q (f x)) := he ▸ hc.to_localInverse hd one_ne_zero
  refine ⟨g ∘ q, ?_, ?_, ?_, ?_⟩
  · rw [Function.comp_apply, ← he]
    exact hs.localInverse_apply_image
  · apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
    exact ((hg.comp (f x) hq).eventually (by simp)).mono fun _ h => h.differentiableAt one_ne_zero
  · have h : ∀ᶠ z in 𝓝 (q (f x)), frame F i f (g z) = z := he ▸ hs.eventually_right_inverse
    filter_upwards [hq.continuousAt.eventually h] with t ht
    constructor
    · simpa [frame, q] using congrFun ht i
    · intro j hj
      simpa [frame, q, hj] using congrFun ht j
  · filter_upwards [hs.eventually_left_inverse] with y hy hm
    change g (frame F i f y) = y at hy
    rwa [frame_eq hm] at hy

end

end SharpLN.Annular.Curve
