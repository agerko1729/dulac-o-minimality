module

public import SharpLN.SmoothVelocity

@[expose] public section

/-!
# The tangent image of an embedded chart

Composing the embedding with a linear left inverse of its
differential gives a local coordinate system. Every nearby
arc in the piece is pulled back by this coordinate system,
even when the arc is only differentiable at the center.
-/

namespace SharpLN.FiberDescent.TangentChart

open SmoothSA Set Function Filter
open scoped Topology

noncomputable section

set_option autoImplicit false

variable {m q k : ℕ} {S : Set (E m)} {x : S} {L : E q →L[ℝ] E k} {B : E m →L[ℝ] E q}
  {b : ℝ} (c : TangentChart S x L B b)

theorem image_velocity (u : E k) : (x.val,c.tangent u) ∈ velocities S := by
  let j := ContinuousLinearMap.toSpanSingleton ℝ u
  let p := fun y => (c.φ y).val
  have hj : j 0 = 0 := map_zero _
  refine ⟨p ∘ j, by simp [p,c.center], ?_, Eventually.of_forall fun t => (c.φ (j t)).prop⟩
  have hd := ((hj.symm ▸ c.derivative.hasFDerivAt).comp 0 j.hasFDerivAt).hasDerivAt
  change HasDerivAt (p ∘ j) (c.tangent ((1 : ℝ) • u)) 0 at hd
  simpa using hd

theorem local_coordinates :
    ∃ g : E m → E k, g x.val = 0 ∧ DifferentiableAt ℝ g x.val ∧
      ∀ᶠ y in 𝓝 x.val, y ∈ S → (c.φ (g y)).val = y := by
  have hi : Injective c.tangent := fun _ _ h => c.rank (congrArg B h)
  obtain ⟨u,hu⟩ := c.tangent.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  let U := u.toContinuousLinearMap
  let F := fun y => U (c.φ y).val
  let e := ContinuousLinearEquiv.refl ℝ (E k)
  have he : U.comp c.tangent = e := ContinuousLinearMap.ext fun w => DFunLike.congr_fun hu w
  have hd : HasStrictFDerivAt F (e : E k →L[ℝ] E k) 0 := by
    rw [← he]
    exact U.hasStrictFDerivAt.comp 0 c.derivative
  let H := hd.localInverse F e 0
  have h₀ : F 0 = U x := by simp [F,c.center]
  have hh : H (U x) = 0 := h₀ ▸ hd.localInverse_apply_image
  refine ⟨H ∘ U,hh,(h₀ ▸ hd.to_localInverse.differentiableAt).comp x.val U.differentiableAt,?_⟩
  obtain ⟨W,hW,ho,hz⟩ := mem_nhds_iff.mp hd.eventually_left_inverse
  let T := fun y : c.U => c.φ y.val
  have ht : IsOpenMap T := by
    apply c.embedded.isInducing.isOpenMap
    change IsOpen (range (c.U.domRestrict c.φ))
    rw [range_domRestrict]
    exact c.image_open
  let A := T '' (Subtype.val ⁻¹' W)
  have hA : IsOpen A := ht _ (ho.preimage continuous_subtype_val)
  obtain ⟨V,hV,hV'⟩ := isOpen_induced_iff.mp hA
  have hx : x.val ∈ V := by
    change x ∈ Subtype.val ⁻¹' V
    rw [hV']
    exact ⟨⟨0,c.zero_mem⟩,hz,c.center⟩
  filter_upwards [hV.mem_nhds hx] with y hy hyS
  have hy' : (⟨y,hyS⟩ : S) ∈ A := hV' ▸ hy
  obtain ⟨z,hz',he'⟩ := hy'
  have he'' : (c.φ z.val).val = y := congrArg Subtype.val he'
  have hh' : H (F z.val) = z.val := hW hz'
  rw [← he'']
  change (c.φ (H (F z.val))).val = _
  rw [hh']

theorem velocity_image {v : E m} (hv : (x.val,v) ∈ velocities S) : ∃ u, c.tangent u = v := by
  obtain ⟨f,hf,hd,hm⟩ := hv
  change f 0 = x.val at hf
  obtain ⟨g,hg,hg',hl⟩ := c.local_coordinates
  have he : (g ∘ f) 0 = 0 := by simp [hf,hg]
  have h' := (hf.symm ▸ hg'.hasFDerivAt).comp_hasDerivAt 0 hd
  have h'' := (he.symm ▸ c.derivative.hasFDerivAt).comp_hasDerivAt 0 h'
  have hc : f =ᶠ[𝓝 0] (fun t => (c.φ t).val) ∘ (g ∘ f) := by
    filter_upwards [(hf ▸ hd.continuousAt.tendsto).eventually hl,hm] with t ht ht'
    exact (ht ht').symm
  exact ⟨_,(h''.congr_of_eventuallyEq hc).unique hd⟩

end
end SharpLN.FiberDescent.TangentChart
