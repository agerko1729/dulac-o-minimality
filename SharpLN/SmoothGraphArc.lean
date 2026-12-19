module

public import SharpLN.SmoothKernelChart
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

@[expose] public section

/-!
# Reading a derivative from a smooth piece of a graph

Any tangent pointing forward with unit parameter speed
determines the derivative of the graph function. Where no
such tangent exists throughout an open parameter interval,
the parameter is locally constant on the piece.
-/

namespace SharpLN.SmoothSA.Patch

open Set Function Filter
open scoped Topology ContDiff

noncomputable section

set_option autoImplicit false

variable {m D : ℕ} (S : Patch m D) (i : Fin m)

theorem graph_derivative {f : ℝ → Space m} (hf : ∀ y ∈ S.source, f (y i) = y)
    {x v : Space m} (hx : x ∈ S.source) (hv : v ∈ S.plane x) (hi : v i = 1) :
    HasDerivAt f v (x i) := by
  obtain ⟨k,L,g,hg,hd,hm,_,ht⟩ := S.kernel_chart hx
  let j := ContinuousLinearMap.toSpanSingleton ℝ (L v)
  let a := g ∘ j
  have h₀ : a 0 = x := by simp [a,hg]
  have hj : j 0 = 0 := map_zero _
  have ha : HasStrictDerivAt a v 0 := by
    have he := ((hj.symm ▸ hd.hasStrictFDerivAt (by simp)).comp 0 j.hasStrictFDerivAt).hasStrictDerivAt
    change HasStrictDerivAt a (fderiv ℝ g (j 0) ((1 : ℝ) • L v)) 0 at he
    rwa [hj,one_smul,ht v hv] at he
  let T : ℝ → ℝ := fun t => a t i
  have hT : HasStrictDerivAt T 1 0 := by
    let c : Space m →L[ℝ] ℝ := ContinuousLinearMap.proj i
    have h := c.hasStrictFDerivAt.comp_hasStrictDerivAt 0 ha
    rwa [show c v = 1 from hi] at h
  let u := hT.localInverse T 1 0 one_ne_zero
  have hu : HasDerivAt u 1 (T 0) := by simpa using (hT.to_localInverse one_ne_zero).hasDerivAt
  have hu' : u (T 0) = 0 := (hT.eventually_left_inverse one_ne_zero).self_of_nhds
  have hmu : ∀ᶠ t in 𝓝 (T 0), a (u t) ∈ S.source := by
    have h' := (hj ▸ j.continuous.tendsto 0).eventually hm
    exact (hu' ▸ hu.continuousAt.tendsto).eventually h'
  have he : f =ᶠ[𝓝 (T 0)] a ∘ u := by
    filter_upwards [hmu,hT.eventually_right_inverse one_ne_zero] with t h₁ h₂
    exact (congrArg f h₂.symm).trans (hf _ h₁)
  have hd' := ((hu'.symm ▸ ha.hasDerivAt).scomp _ hu).congr_of_eventuallyEq he
  simpa [T,h₀] using hd'

theorem countable_parameters {U : Set ℝ} (hU : IsOpen U)
    (hn : ∀ x ∈ S.source, x i ∈ U → ∀ v ∈ S.plane x, v i ≠ 1) :
    {t | t ∈ U ∧ ∃ x ∈ S.source, x i = t}.Countable := by
  let Y := {x | x ∈ S.source ∧ x i ∈ U}
  let p : Y → ℝ := fun y => y.val i
  have hloc (x : Y) : ∀ᶠ y in 𝓝 x, p y = p x := by
    let c : Space m →L[ℝ] ℝ := ContinuousLinearMap.proj i
    have he (y) (hy : y ∈ S.source) (hi : y i ∈ U) : ∀ v ∈ S.plane y, fderiv ℝ c y v = 0 := by
      intro v hv
      rw [c.fderiv]
      change v i = 0
      by_contra h
      exact hn y hy hi _ ((S.plane y).smul_mem (v i)⁻¹ hv) (inv_mul_cancel₀ h)
    have h := S.locally_constant (f := c) x.prop.1 (by
      filter_upwards [(c.continuous.tendsto x.val).eventually (hU.mem_nhds x.prop.2)] with y hy hy'
      exact ⟨c.differentiableAt,he y hy' hy⟩)
    filter_upwards [(continuous_subtype_val.tendsto x).eventually h] with y hy
    exact hy y.prop.1
  obtain ⟨A,hA,hd⟩ := TopologicalSpace.exists_countable_dense Y
  refine (hA.image p).mono ?_
  rintro t ⟨ht,x,hx,rfl⟩
  let y : Y := ⟨x,hx,ht⟩
  obtain ⟨v,hv,he⟩ := ((mem_closure_iff_frequently.mp (hd y)).and_eventually (hloc y)).exists
  exact ⟨v,hv,he⟩

end
end SharpLN.SmoothSA.Patch
