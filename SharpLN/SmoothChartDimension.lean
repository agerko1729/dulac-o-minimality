module

public import SharpLN.SmoothDimensionDrop
public import SharpLN.SmoothFrontier

@[expose] public section

/-!
# Dimension of a factored piece

Every tangent of a regular subpiece is realized by an
arc. It is therefore in the range of the embedded
tangent chart of the containing piece.
-/

namespace SharpLN.SmoothSA

open Set Function Filter FiberDescent
open scoped Topology

noncomputable section

set_option autoImplicit false

variable {m k q D d : ℕ} {a : ℕ → ℕ} {b η : ℝ} {p : Piece m k}

theorem Patch.plane_velocity (P : Patch m d) {x v : Space m} (hx : x ∈ P.source)
    (hv : v ∈ P.plane x) : (x,v) ∈ velocities P.source := by
  obtain ⟨n,L,g,hg,hd,hin,_,hr⟩ := P.kernel_chart hx
  let j := ContinuousLinearMap.toSpanSingleton ℝ (L v)
  have hj : j 0 = 0 := map_zero _
  refine ⟨g ∘ j,by simp [hg],?_,(hj ▸ j.continuous.tendsto 0).eventually hin⟩
  have he := ((hj.symm ▸ (hd.differentiableAt (by simp)).hasFDerivAt).comp 0 j.hasFDerivAt).hasDerivAt
  change HasDerivAt (g ∘ j) (fderiv ℝ g (j 0) ((1 : ℝ) • L v)) 0 at he
  simpa only [hj,one_smul,hr v hv] using he

theorem Patch.velocity_plane (P : Patch m d) {x v : Space m}
    (h : (x,v) ∈ velocities P.source) : v ∈ P.plane x := by
  obtain ⟨g,hg,hd,hin⟩ := h
  have h' := ((smooth_equations P.polys).differentiable (by simp) (g 0)).hasFDerivAt.comp_hasDerivAt 0 hd
  have he : equations P.polys ∘ g =ᶠ[𝓝 0] fun _ => 0 := hin.mono fun _ ht => P.zero _ ht
  have hz := h'.unique ((hasDerivAt_const _ _).congr_of_eventuallyEq he)
  change g 0 = x at hg
  rw [hg] at hz
  exact hz

def flat (S : Set (E m)) := (EuclideanSpace.equiv (Fin m) ℝ).symm ⁻¹' S

theorem flat_cost {S : Set (E m)} (h : SignBudget coords S D) : SignBudget id (flat S) D := by
  obtain ⟨t,h₁,h₂,h₃⟩ := h
  exact ⟨t,h₁,h₂,fun _ _ he => h₃ _ _ he⟩

theorem Patch.chart_dimension (P : Patch m d) (c : Presentation q b η D p)
    (hs : P.source ⊆ flat p.source) {x : Space m} (hx : x ∈ P.source) :
    Module.finrank ℝ (P.plane x) ≤ k := by
  let e := EuclideanSpace.equiv (Fin m) ℝ
  obtain ⟨C⟩ := c.charts ⟨e.symm x,hs hx⟩
  let F := (e.toContinuousLinearMap.comp C.tangent).toLinearMap
  have he : P.plane x ≤ LinearMap.range F := by
    intro v hv
    have hp := velocity_map e.symm.toContinuousLinearMap (S := P.source) (T := p.source)
      (fun _ hy => hs hy) (P.plane_velocity hx hv)
    obtain ⟨u,hu⟩ := C.velocity_image hp
    exact ⟨u,(congrArg e hu).trans (e.apply_symm_apply v)⟩
  simpa [E] using (Submodule.finrank_mono he).trans F.finrank_range_le

theorem chart_dimension (ha : SmoothCover a) (hq : QE) (c : Presentation q b η D p) :
    DimLT (flat p.source) (k+1) := by
  have hs : SA (· ∈ flat p.source) := ⟨_,flat_cost c.piece_cost⟩
  obtain ⟨d,n,T,hT⟩ := hs.patches ha
  rw [hT]
  refine DimLT.iUnion fun i => ?_
  rcases (T i).source.eq_empty_or_nonempty with he | ⟨x,hx⟩
  · rw [he]
    exact DimLT.empty _
  have := (T i).chart_dimension c (hT.symm ▸ subset_iUnion (fun j => (T j).source) i) hx
  have := (T i).dim hx
  exact (T i).dim_lt ha hq (by omega)

theorem chart_boundary (ha : SmoothCover a) (hq : QE) (c : Presentation q b η D p) :
    DimLT (closure (flat p.source) \ flat p.source) k :=
  SA.frontier_drop ⟨_,flat_cost c.piece_cost⟩ ha hq (chart_dimension ha hq c)

end
end SharpLN.SmoothSA
