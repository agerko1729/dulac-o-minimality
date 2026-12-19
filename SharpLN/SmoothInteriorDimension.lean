module

public import SharpLN.SmoothChartDimension
public import SharpLN.SmoothSampleInterior

@[expose] public section

/-!
# Interior in the original chart

At a relative interior point, arcs of the original
piece remain in the subpiece for small time. This
supplies the reverse tangent dimension inequality.
-/

namespace SharpLN.SmoothSA

open Set Function Filter FiberDescent
open scoped Topology

noncomputable section

set_option autoImplicit false

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {S T : Set X}

theorem interior_velocity {x : S} (hx : x ∈ interior (Subtype.val ⁻¹' T))
    {v : X} (hv : (x.val,v) ∈ velocities S) : (x.val,v) ∈ velocities T := by
  obtain ⟨W,ho,he⟩ := isOpen_induced_iff.mp (isOpen_interior (s := (Subtype.val ⁻¹' T : Set S)))
  have hx' : x.val ∈ W := show x ∈ Subtype.val ⁻¹' W from he.symm ▸ hx
  obtain ⟨g,hg,hd,hm⟩ := hv
  refine ⟨g,hg,hd,?_⟩
  filter_upwards [hm,(hg ▸ hd.continuousAt.tendsto).eventually (ho.mem_nhds hx')] with t ht ht'
  have hh := interior_subset (show (⟨g t,ht⟩ : S) ∈ interior (Subtype.val ⁻¹' T) from he ▸ ht')
  exact hh

variable {m k q D d : ℕ} {b η : ℝ} {p : Piece m k}

theorem Patch.interior_dimension (P : Patch m d) (c : Presentation q b η D p)
    (hs : P.sourceE ⊆ p.source) {x : p.source} (hx : x ∈ interior (Subtype.val ⁻¹' P.sourceE)) :
    P.r+k=m := by
  let e := EuclideanSpace.equiv (Fin m) ℝ
  have hx' := interior_subset hx
  change e x.val ∈ P.source at hx'
  have hd := P.chart_dimension c (fun _ h => hs h) hx'
  obtain ⟨C⟩ := c.charts x
  let F := (e.toContinuousLinearMap.comp C.tangent).toLinearMap
  have hi : Injective F := fun _ _ he => C.rank (congrArg (c.B x.val) (e.injective he))
  have hh : F.range ≤ P.plane (e x.val) := by
    rintro _ ⟨u,rfl⟩
    have hp := interior_velocity hx (C.image_velocity u)
    exact P.velocity_plane (velocity_map e.toContinuousLinearMap (T := P.source) (fun _ hu => hu) hp)
  have h : k ≤ Module.finrank ℝ (P.plane (e x.val)) := by
    have he := Submodule.finrank_mono hh
    rw [LinearMap.finrank_range_of_inj hi] at he
    simpa [E] using he
  have := P.dim hx'
  omega

theorem map_continuous (c : Presentation q b η D p) : Continuous p.map := by
  rw [c.map_eq]
  apply c.L.continuous.comp
  exact (show ContinuousOn c.H p.source from fun x hx =>
    (c.smooth x (c.included hx)).continuousAt.continuousWithinAt).domRestrict

end
end SharpLN.SmoothSA
