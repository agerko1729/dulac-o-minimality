module

public import SharpPfaffian.Geometry.Curve

@[expose] public section

/-!
# Continuing a regular coordinate along a component

The one-dimensional patches are open, relatively connected
and injective under the same projection. This gives a smooth
section over the entire image of each connected component.
-/

namespace SharpLN.Triangular

open LN Presentation Set Filter Function Module
open scoped Topology

set_option autoImplicit false

noncomputable section

variable {m : ℕ} {S : Set (RealSpace m)}
  {t : RealSpace m → Submodule ℝ (RealSpace m)} {i : Fin m}

def projection (S : Set (RealSpace m)) (i : Fin m) (x : S) := x.val i

theorem projection_continuous : Continuous (projection S i) :=
  (continuous_apply _).comp continuous_subtype_val

namespace CurveChart

variable {x : S} (c : CurveChart S t i x.val)

theorem inside : Tendsto c.u (𝓝 (x.val i)) (𝓝[S] x.val) :=
  tendsto_nhdsWithin_iff.mpr
    ⟨by simpa only [c.eq] using c.smooth.continuousAt.tendsto,c.forward.mono fun _ h => h.1⟩

include c in
theorem projects {U : Set S} (hU : U ∈ 𝓝 x) : projection S i '' U ∈ 𝓝 (x.val i) := by
  filter_upwards [c.inside.eventually (mem_nhds_subtype_iff_nhdsWithin.mp hU),c.forward] with a ha ha'
  obtain ⟨y,hy,he⟩ := ha
  exact ⟨y,hy,(congrFun he i).trans ha'.2⟩

include c in
theorem patch : ∃ A, x ∈ A ∧ ExpCrossing.Patch (projection S i) A := by
  obtain ⟨U,hU,ho,hx⟩ := mem_nhds_iff.mp ((eventually_nhds_subtype_iff S x _).mpr c.back)
  have hs := (c.inside.eventually (mem_nhds_subtype_iff_nhdsWithin.mp (ho.mem_nhds hx))).and
    (c.forward.and (c.smooth.eventually (by simp)))
  obtain ⟨a,b,hab,hh⟩ := mem_nhds_iff_exists_Ioo_subset.mp hs
  let A := U ∩ projection S i ⁻¹' Ioo a b
  have he : Subtype.val '' A = c.u '' Ioo a b := by
    ext v
    constructor
    · rintro ⟨z,⟨hz,hz'⟩,rfl⟩
      exact ⟨z.val i,hz',hU hz⟩
    · rintro ⟨r,hr,rfl⟩
      obtain ⟨y,hy,he⟩ := (hh hr).1
      refine ⟨y,⟨hy,?_⟩,he⟩
      change y.val i ∈ Ioo a b
      rwa [he,(hh hr).2.1.2]
  refine ⟨A,⟨hx,hab⟩,ho.inter (isOpen_Ioo.preimage projection_continuous),?_,?_⟩
  · rw [← Topology.IsInducing.subtypeVal.isPreconnected_image,he]
    exact isPreconnected_Ioo.image _ fun _ hr => (hh hr).2.2.continuousAt.continuousWithinAt
  · intro y hy z hz he
    exact Subtype.ext ((hU hy.1).symm.trans ((congrArg c.u he).trans (hU hz.1)))

theorem pivot : deriv c.u (x.val i) i = 1 := by
  let p : RealSpace m →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have he : p ∘ c.u =ᶠ[𝓝 (x.val i)] id := c.forward.mono fun _ h => h.2
  have hd := p.hasFDerivAt.comp_hasDerivAt (x.val i) (c.smooth.differentiableAt one_ne_zero).hasDerivAt
  exact hd.unique ((hasDerivAt_id _).congr_of_eventuallyEq he)

end CurveChart

def CurveSheets (S : Set (RealSpace m)) (t : RealSpace m → Submodule ℝ (RealSpace m)) (i : Fin m) :=
  ∀ x : S, Nonempty (CurveChart S t i x.val)

namespace CurveSheets

variable (h : CurveSheets S t i) (x : S)

include h in
theorem inj : InjOn (projection S i) (connectedComponent x) := by
  have ho : IsOpenMap (projection S i) := by
    intro U hU
    refine isOpen_iff_mem_nhds.mpr ?_
    rintro _ ⟨y,hy,rfl⟩
    exact (h y).some.projects (hU.mem_nhds hy)
  intro y hy z hz he
  rw [connectedComponent_eq hz] at hy
  exact ExpCrossing.injective_on_component projection_continuous ho (fun w => (h w).some.patch) hy he

include h in
theorem parametrization :
    ∃ u : ℝ → RealSpace m, ∀ y ∈ connectedComponent x,
      u (y.val i) = y.val ∧ ContDiffAt ℝ 1 u (y.val i) ∧
        deriv u (y.val i) ∈ t y.val ∧ deriv u (y.val i) i = 1 := by
  classical
  let P (a : ℝ) := ∃ y ∈ connectedComponent x, y.val i = a
  let u (a : ℝ) := if ha : P a then ha.choose.val else x.val
  have hu (y : S) (hy : y ∈ connectedComponent x) : u (y.val i) = y.val := by
    have hy' : P (y.val i) := ⟨y,hy,rfl⟩
    unfold u
    rw [dite_eq_left hy']
    exact congrArg Subtype.val (h.inj x hy'.choose_spec.1 hy hy'.choose_spec.2)
  refine ⟨u,fun y hy => ?_⟩
  obtain ⟨c⟩ := h y
  obtain ⟨A,hA,ha⟩ := c.patch
  have hsub : A ⊆ connectedComponent x := by
    rw [connectedComponent_eq hy]
    exact ha.preconnected.subset_connectedComponent hA
  have he : u =ᶠ[𝓝 (y.val i)] c.u := by
    filter_upwards [c.inside.eventually (mem_nhds_subtype_iff_nhdsWithin.mp (ha.isOpen.mem_nhds hA)),
      c.forward] with r hr hr'
    obtain ⟨z,hz,hz'⟩ := hr
    have hi : z.val i = r := (congrFun hz' i).trans hr'.2
    exact (congrArg u hi.symm).trans ((hu z (hsub hz)).trans hz')
  refine ⟨hu y hy,c.smooth.congr_of_eventuallyEq he,?_⟩
  rw [he.deriv_eq]
  exact ⟨c.velocity,c.pivot⟩

end CurveSheets
end
end SharpLN.Triangular
