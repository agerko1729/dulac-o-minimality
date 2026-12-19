module

public import SharpLN.SmoothSemialgebraic
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

@[expose] public section

/-!
# Inverse parametrizations of regular levels

Complete the equations with projected linear coordinates.
Restrict the local inverse to a coordinate plane. The tangent
of the resulting parametrization lies in the kernel of the
equations and recovers the chosen coordinates exactly.
-/

namespace SharpLN.SmoothSA

open FiberDescent Set Filter Function
open scoped Topology ContDiff

noncomputable section

set_option autoImplicit false

variable {m k r : ℕ} {S : Set (E m)} (x : S) (f : E m → Space r) (L : E m →L[ℝ] E k)

def completeMap (u : E m) := (f u,L u - L x)

theorem inverse_slice (hf : ContDiff ℝ ω f) (hz : ∀ u ∈ S, f u = 0)
    (hs : ∀ᶠ u in 𝓝 x.val, f u = 0 → u ∈ S)
    (hr : Bijective ((fderiv ℝ f x.val).prod L)) :
    ∃ g : E k → E m, g 0 = x.val ∧ ContDiffAt ℝ ω g 0 ∧
      (∀ᶠ y in 𝓝 0, g y ∈ S ∧ L (g y) - L x = y) ∧
      (∀ᶠ u in 𝓝 x.val, u ∈ S → g (L u - L x) = u) ∧
      ∀ w, fderiv ℝ f x.val (fderiv ℝ g 0 w) = 0 ∧ L (fderiv ℝ g 0 w) = w := by
  let F := completeMap x f L
  let e := ContinuousLinearEquiv.ofBijective ((fderiv ℝ f x.val).prod L)
    (LinearMap.ker_eq_bot.mpr hr.1) (LinearMap.range_eq_top.mpr hr.2)
  have hc : ContDiffAt ℝ ω F x.val := (hf.prodMk (L.contDiff.sub contDiff_const)).contDiffAt
  have hd : HasFDerivAt F (e : E m →L[ℝ] Space r × E k) x.val :=
    (hf.differentiable (by simp) _).hasFDerivAt.prodMk (L.hasFDerivAt.sub_const _)
  have hh := hc.hasStrictFDerivAt' hd (by simp)
  let q : E k →L[ℝ] Space r × E k := ContinuousLinearMap.inr ℝ _ _
  let G := hc.localInverse hd (by simp)
  let g := G ∘ q
  have he : F x = q 0 := by simp [F, completeMap, hz _ x.prop, q]
  have hg : g 0 = x.val := by
    change G (q 0) = _
    rw [← he]
    exact hh.localInverse_apply_image
  have hdg : ContDiffAt ℝ ω g 0 :=
    (he ▸ hc.to_localInverse hd (by simp)).comp 0 q.contDiff.contDiffAt
  have hgq : F ∘ g =ᶠ[𝓝 0] q := by
    have h := hh.eventually_right_inverse
    rw [he] at h
    exact (q.continuous.tendsto 0).eventually h
  refine ⟨g,hg,hdg,?_,?_,?_⟩
  · have h := (hg ▸ hdg.continuousAt.tendsto).eventually hs
    filter_upwards [hgq,h] with y hy hy'
    exact ⟨hy' (congrArg Prod.fst hy),congrArg Prod.snd hy⟩
  · filter_upwards [hh.eventually_left_inverse] with u hu hu'
    change G (F u) = u at hu
    simpa only [g, F, completeMap, Function.comp_apply, hz u hu', q, ContinuousLinearMap.inr_apply] using hu
  · have h := (hg.symm ▸ hd).comp 0 (hdg.differentiableAt (by simp)).hasFDerivAt
    have h' := h.unique (q.hasFDerivAt.congr_of_eventuallyEq hgq)
    intro w
    have heq := DFunLike.congr_fun h' w
    exact ⟨congrArg Prod.fst heq,congrArg Prod.snd heq⟩

end
end SharpLN.SmoothSA
