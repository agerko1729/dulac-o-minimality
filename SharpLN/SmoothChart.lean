module

public import SharpLN.SmoothInverse

@[expose] public section

/-!
# Projected charts of a regular piece

The parameter domain and the image are both open in the
appropriate spaces. The inverse coordinate projection
also witnesses that the parametrization is an embedding.
-/

namespace SharpLN.SmoothSA

open FiberDescent Set Filter Function
open scoped Topology ContDiff

noncomputable section

set_option autoImplicit false

variable {m q k r : ℕ} {S : Set (E m)} {b : ℝ}

theorem projected_chart (x : S) (f : E m → Space r) (L : E q →L[ℝ] E k) (B : E m →L[ℝ] E q)
    (hf : ContDiff ℝ ω f) (hz : ∀ u ∈ S, f u = 0)
    (hs : ∀ᶠ u in 𝓝 x.val, f u = 0 → u ∈ S)
    (hr : Bijective ((fderiv ℝ f x.val).prod (L.comp B)))
    (ha : ∀ v, fderiv ℝ f x.val v = 0 → b * ‖B v‖ ≤ ‖L (B v)‖) :
    Nonempty (TangentChart S x L B b) := by
  classical
  obtain ⟨g,hg,hdg,hin,hout,ht⟩ := inverse_slice x f (L.comp B) hf hz hs hr
  let p := fun v => L (B v) - L (B x.val)
  have hp : Continuous p := (L.continuous.comp B.continuous).sub continuous_const
  obtain ⟨A,hA,hAo,hx⟩ := mem_nhds_iff.mp hout
  have ha' : ∀ᶠ y in 𝓝 0, g y ∈ A := (hg ▸ hdg.continuousAt.tendsto).eventually (hAo.mem_nhds hx)
  obtain ⟨U,hU,ho,h0⟩ := mem_nhds_iff.mp (hin.and (ha'.and (hdg.eventually (by simp))))
  let φ (y : E k) : S := if h : y ∈ U then ⟨g y,(hU h).1.1⟩ else x
  have hφ (y) (hy : y ∈ U) : (φ y).val = g y := by simp [φ,hy]
  have he : (fun y => (φ y).val) =ᶠ[𝓝 0] g := Filter.mem_of_superset (ho.mem_nhds h0) hφ
  have hd : ContDiffOn ℝ ∞ (fun y => (φ y).val) U := by
    intro y hy
    exact (((hU hy).2.2.of_le le_top).congr_of_eventuallyEq
      (Filter.mem_of_superset (ho.mem_nhds hy) hφ)).contDiffWithinAt
  have hi : Topology.IsEmbedding (fun y : U => φ y) := by
    have hc : Continuous (fun y : U => φ y.val) :=
      Topology.IsInducing.subtypeVal.continuous_iff.mpr hd.continuousOn.domRestrict
    have hh : (fun v : S => p v.val) ∘ (fun y : U => φ y.val) = Subtype.val := by
      funext y
      simp only [Function.comp_apply, hφ _ y.prop]
      exact (hU y.prop).1.2
    exact Topology.IsEmbedding.of_comp hc (hp.comp continuous_subtype_val)
      (hh.symm ▸ Topology.IsEmbedding.subtypeVal)
  have he' : φ '' U = Subtype.val ⁻¹' (A ∩ p ⁻¹' U) := by
    ext v
    constructor
    · rintro ⟨y,hy,rfl⟩
      have hy' : p (g y) = y := (hU hy).1.2
      change (φ y).val ∈ A ∧ p (φ y).val ∈ U
      rw [hφ y hy,hy']
      exact ⟨(hU hy).2.1,hy⟩
    · rintro ⟨hv,hp'⟩
      exact ⟨_,hp',Subtype.ext ((hφ _ hp').trans (hA hv v.prop))⟩
  refine ⟨⟨φ, Subtype.ext ((hφ _ h0).trans hg), U,ho,h0,hi,?_,hd, fderiv ℝ g 0, ?_,?_,?_⟩⟩
  · rw [he']
    exact (hAo.inter (ho.preimage hp)).preimage continuous_subtype_val
  · rw [← he.fderiv_eq]
    exact (hdg.congr_of_eventuallyEq he).hasStrictFDerivAt (by simp)
  · exact fun u v h => (ht u).2.symm.trans ((congrArg L h).trans (ht v).2)
  · exact fun u => ha _ (ht u).1

end
end SharpLN.SmoothSA
