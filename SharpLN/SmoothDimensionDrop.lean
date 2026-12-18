module

public import SharpLN.SmoothDimension
public import SharpLN.SmoothGenericClosure

@[expose] public section

/-!
# Dimension of the added boundary

At dimensions at least the largest tangent dimension,
generic fibers are finite. Closure commutes with generic
slicing, and a finite slice is already closed. Hence the
added boundary avoids every such slice generically.
-/

namespace SharpLN.SmoothSA

open Set Function Filter
open scoped Topology

noncomputable section

set_option autoImplicit false

variable {m k d : ℕ} {a : ℕ → ℕ} {S : Set (Space m)}

theorem Patch.generic_finite (P : Patch m d) (ha : SmoothCover a) (hq : QE)
    (L : Space m →L[ℝ] Space k) (h : ∀ x ∈ P.source, Module.finrank ℝ (P.plane x) ≤ k) :
    ∀ᵇ y, (P.source ∩ L ⁻¹' {y}).Finite := by
  filter_upwards [P.regular_projection L ha hq] with y hy
  let Y := P.source ∩ L ⁻¹' {y}
  have hi (x : Space m) (hx : x ∈ Y) : Injective (L.comp (P.plane x).subtypeL) := by
    let A := (L.comp (P.plane x).subtypeL).toLinearMap
    have he : Surjective A := hy x hx.1 hx.2
    have hd : Module.finrank ℝ (P.plane x) ≤ Module.finrank ℝ (Space k) := by
      simpa [Space] using h x hx.1
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (hd.antisymm (LinearMap.finrank_le_finrank_of_surjective he))).mpr he
  have h₀ : SA (· ∈ P.source) := ⟨d,P.cost⟩
  have hs : SA (· ∈ Y) := h₀.and ((exprs_linear L).eq fun _ => Expr.const _)
  obtain ⟨D,n,c,hc⟩ := hs.patches ha
  change Y.Finite
  rw [hc]
  refine finite_iUnion fun i => (c i).finite_of_zero fun x hx v hv => ?_
  have hsub : (c i).source ⊆ Y := hc.symm ▸ subset_iUnion (fun j => (c j).source) i
  have hmem := (c i).plane_mono P (hsub.trans inter_subset_left) hx hv
  let w : P.plane x := ⟨v,hmem⟩
  have hz : L v = 0 := by
    funext j
    exact (c i).fixed_linear ((ContinuousLinearMap.proj j).comp L) (y j)
      (fun _ hu => congrFun (hsub hu).2 j) hx hv
  have he : w = 0 := hi x (hsub hx) (by rw [map_zero]; exact hz)
  exact congrArg Subtype.val he

theorem SA.generic_finite (hs : SA (· ∈ S)) (ha : SmoothCover a) (hq : QE)
    (L : Space m →L[ℝ] Space k) (h : DimLT S (k+1)) :
    ∀ᵇ y, (S ∩ L ⁻¹' {y}).Finite := by
  obtain ⟨D,n,c,hc⟩ := hs.patches ha
  have hh (i) := (c i).generic_finite ha hq L fun x hx =>
    Nat.lt_succ_iff.mp (h.patch (c i) (hc.symm ▸ subset_iUnion (fun j => (c j).source) i) hx)
  filter_upwards [eventually_all.mpr hh] with y hy
  rw [hc,iUnion_inter]
  exact finite_iUnion hy

theorem SA.frontier_drop (hs : SA (· ∈ S)) (ha : SmoothCover a) (hq : QE) (h : DimLT S (k+1)) :
    DimLT (closure S \ S) k := by
  intro l hl L
  filter_upwards [hs.generic_closure ha hq L, hs.generic_finite ha hq L
    (h.mono Subset.rfl (Nat.succ_le_succ hl))] with y h₁ h₂
  rintro ⟨x,⟨hx,hx'⟩,hxy⟩
  have hh := h₁ ⟨hx,hxy⟩
  rw [h₂.isClosed.closure_eq] at hh
  exact hx' hh.1

theorem SA.dim_closure (hs : SA (· ∈ S)) (ha : SmoothCover a) (hq : QE) (h : DimLT S k) :
    DimLT (closure S) k := by
  refine (h.union (hs.frontier_drop ha hq (h.mono Subset.rfl (Nat.le_succ k)))).mono ?_ le_rfl
  intro x hx
  by_cases hx' : x ∈ S
  · exact Or.inl hx'
  · exact Or.inr ⟨hx,hx'⟩

end
end SharpLN.SmoothSA
