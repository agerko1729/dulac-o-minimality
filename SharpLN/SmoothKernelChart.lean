module

public import SharpLN.SmoothPatch
public import SharpLN.SmoothInverse
import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

/-!
# Analytic patch charts with the full kernel as tangent

Locally every patch point is parametrized by a coordinate
projection. The derivative of the inverse parametrization
recovers every vector in the kernel of the regular equations.
-/

namespace SharpLN.SmoothSA.Patch

open Ordinary Set Function Filter FiberDescent Minors
open scoped Topology ContDiff

noncomputable section

set_option autoImplicit false

variable {m D : ℕ} (S : Patch m D) {x : Space m}

theorem kernel_chart (hx : x ∈ S.source) :
    ∃ (k : ℕ) (L : Space m →L[ℝ] E k) (g : E k → Space m),
      g 0 = x ∧ ContDiffAt ℝ ω g 0 ∧ (∀ᶠ y in 𝓝 0, g y ∈ S.source) ∧
      (∀ᶠ y in 𝓝 x, y ∈ S.source → g (L y - L x) = y) ∧
      ∀ v ∈ S.plane x, fderiv ℝ g 0 (L v) = v := by
  let e := EuclideanSpace.equiv (Fin m) ℝ
  let z : S.sourceE := ⟨e.symm x,hx⟩
  let A := fderiv ℝ (level S.polys) z.val
  let K := ContinuousLinearMap.id ℝ (E m)
  let k := Module.finrank ℝ (S.plane x)
  obtain ⟨_,s,hs⟩ := complete_rank A K (S.rank_E z.prop) (fun _ _ h => h) (S.dim hx)
  let J := (projection s).comp K
  have h₁ : ∀ᶠ y in 𝓝 z.val, level S.polys y = 0 → y ∈ S.sourceE :=
    (e.continuous.tendsto z.val).eventually (S.local_eq x hx)
  obtain ⟨g,hg,hd,hin,hout,ht⟩ := inverse_slice z (level S.polys) J (level_smooth _)
    (fun _ hu => S.zero _ hu) h₁ (complete_bijective A K s (S.dim hx) hs)
  let L := J.comp e.symm.toContinuousLinearMap
  refine ⟨k,L,e ∘ g,?_,e.contDiff.contDiffAt.comp 0 hd,hin.mono (fun _ h => h.1),?_,?_⟩
  · change e (g 0) = x
    rw [hg]
    exact e.apply_symm_apply x
  · filter_upwards [(e.symm.continuous.tendsto x).eventually hout] with y hy hy'
    exact (congrArg e (hy hy')).trans (e.apply_symm_apply y)
  · intro v hv
    have h : fderiv ℝ g 0 (L v) = e.symm v := by
      apply hs
      refine Prod.ext ?_ (ht (L v)).2
      change A _ = A _
      rw [show A (fderiv ℝ g 0 (L v)) = 0 from (ht (L v)).1]
      exact ((level_deriv _ z.val (e.symm v)).trans hv).symm
    have he := (e.hasFDerivAt.comp 0 (hd.differentiableAt (by simp)).hasFDerivAt).fderiv
    rw [he,ContinuousLinearMap.comp_apply,h]
    exact e.apply_symm_apply v

theorem locally_constant (hx : x ∈ S.source) {f : Space m → ℝ}
    (hf : ∀ᶠ y in 𝓝 x, y ∈ S.source → DifferentiableAt ℝ f y ∧ ∀ v ∈ S.plane y, fderiv ℝ f y v = 0) :
    ∀ᶠ y in 𝓝 x, y ∈ S.source → f y = f x := by
  obtain ⟨k,L,g,hg,hd,hin,hout,_⟩ := S.kernel_chart hx
  have hF := (hg ▸ hd.continuousAt.tendsto).eventually hf
  obtain ⟨r,hr,hB⟩ := Metric.mem_nhds_iff.mp (hin.and (hF.and (hd.eventually (by simp))))
  have hg' (y) (hy : y ∈ Metric.ball (0 : E k) r) : HasFDerivAt (f ∘ g) (0 : E k →L[ℝ] ℝ) y := by
    have h := hB hy
    have hgy := (h.2.2.differentiableAt (by simp)).hasFDerivAt
    obtain ⟨hf',hf''⟩ := h.2.1 h.1
    have he : equations S.polys ∘ g =ᶠ[𝓝 y] fun _ => 0 :=
      Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hy) (fun z hz => S.zero _ (hB hz).1)
    have hh := ((smooth_equations S.polys).differentiable (by simp) _).hasFDerivAt.comp y hgy
    have he' := hh.unique ((hasFDerivAt_const _ _).congr_of_eventuallyEq he)
    have hz : (fderiv ℝ f (g y)).comp (fderiv ℝ g y) = 0 :=
      ContinuousLinearMap.ext fun v => hf'' _ (DFunLike.congr_fun he' v)
    rw [← hz]
    exact hf'.hasFDerivAt.comp y hgy
  have hc : Tendsto (fun y => L y - L x) (𝓝 x) (𝓝 0) := by
    simpa using (L.continuous.tendsto x).sub (tendsto_const_nhds (x := L x))
  filter_upwards [hout,hc.eventually (Metric.ball_mem_nhds _ hr)] with y hy hy' hy''
  have he := (convex_ball (0 : E k) _).is_const_of_fderivWithin_eq_zero
    (fun t ht => (hg' t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (hg' t ht).hasFDerivWithinAt.fderivWithin (Metric.isOpen_ball.uniqueDiffOn t ht))
    hy' (Metric.mem_ball_self hr)
  simpa only [Function.comp_apply,hy hy'',hg] using he

end
end SharpLN.SmoothSA.Patch
