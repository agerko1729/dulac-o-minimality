module

public import SharpLN.SmoothGerms
public import SharpLN.SmoothKernelChart
import Mathlib.Topology.LocallyConstant.Basic

@[expose] public section

/-!
# Finite images of functions constant along tangents

The differential kills the patch tangent space everywhere.
The image is therefore constant on each of the finitely
many connected components.
-/

namespace SharpLN.SmoothSA.Patch

open Set Function Filter
open scoped Topology

noncomputable section

set_option autoImplicit false

variable {m D : ℕ} (S : Patch m D)

theorem finite_image_locally_constant {α : Type} {f : Space m → α}
    (h : ∀ x ∈ S.source, ∀ᶠ y in 𝓝 x, y ∈ S.source → f y = f x) : (f '' S.source).Finite := by
  have h' : IsLocallyConstant (S.source.domRestrict f) := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro x
    filter_upwards [(continuous_subtype_val.tendsto x).eventually (h _ x.prop)] with y hy
    exact hy y.prop
  let Q := ConnectedComponents S.source
  have : Finite Q := SA.components (p := (· ∈ S.source)) ⟨D,S.cost⟩
  choose r hr using (ConnectedComponents.surjective_coe (α := S.source))
  refine (finite_range (fun i : Q => f (r i))).subset ?_
  rintro y ⟨x,hx,rfl⟩
  let X : S.source := ⟨x,hx⟩
  let i := ConnectedComponents.mk X
  exact ⟨i,h'.apply_eq_of_isPreconnected isPreconnected_connectedComponent
    (ConnectedComponents.coe_eq_coe'.mp (hr i)) mem_connectedComponent⟩

theorem finite_image {f : Space m → ℝ} (hf : ∀ x ∈ S.source, DifferentiableAt ℝ f x)
    (hv : ∀ x ∈ S.source, ∀ v ∈ S.plane x, fderiv ℝ f x v = 0) : (f '' S.source).Finite :=
  S.finite_image_locally_constant fun _ hx =>
    S.locally_constant hx (Eventually.of_forall fun y hy => ⟨hf y hy,hv y hy⟩)

theorem finite_of_zero (h : ∀ x ∈ S.source, ∀ v ∈ S.plane x, v = 0) : S.source.Finite := by
  rw [← image_id S.source]
  refine S.finite_image_locally_constant fun x hx => ?_
  have he (i : Fin m) : ∀ᶠ y in 𝓝 x, y ∈ S.source → y i = x i := by
    let f : Space m →L[ℝ] ℝ := ContinuousLinearMap.proj i
    refine S.locally_constant (f := f) hx (Eventually.of_forall fun y hy =>
      ⟨f.differentiableAt,fun v hv => ?_⟩)
    rw [h y hy v hv,map_zero]
  filter_upwards [eventually_all.mpr he] with y hy hmem
  exact funext fun i => hy i hmem

end
end SharpLN.SmoothSA.Patch
