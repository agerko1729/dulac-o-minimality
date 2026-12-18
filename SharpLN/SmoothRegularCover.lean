module

public import SharpLN.SmoothRegularStep
public import SharpLN.SmoothSubpiece
public import SharpLN.SmoothInteriorDimension
import Mathlib.Data.Set.Card.Arithmetic

@[expose] public section

/-!
# Reduction to regular implicit pieces

Only pieces with nonempty relative interior contribute
to a moved sample. They have the full dimension and
inherit the transversality of the original presentation.
-/

namespace SharpLN.SmoothSA

open Set Function FiberDescent Ordinary

noncomputable section

set_option autoImplicit false

variable {m k q d D n V N : ℕ} {b η : ℝ} {p : Piece m k} (c : Presentation q b η D p)

theorem Patch.cover_fiber (P : Patch m d) (z : E k) :
    (Subtype.val ⁻¹' P.sourceE ∩ p.map ⁻¹' {z}).encard ≤ ((P.piece c c.L).map ⁻¹' {z}).encard := by
  rw [← Subtype.val_injective.encard_image (Subtype.val ⁻¹' P.sourceE ∩ p.map ⁻¹' {z}),
    ← Subtype.val_injective.encard_image ((P.piece c c.L).map ⁻¹' {z})]
  refine encard_mono ?_
  rintro _ ⟨x,⟨hx,hz⟩,rfl⟩
  rw [c.map_eq] at hz
  exact ⟨⟨x.val,hx⟩,hz,rfl⟩

theorem count_full_pieces (hlt : η < b) (u : Fin n → Patch m d)
    (hu : p.source = ⋃ i, (u i).sourceE)
    (h : ∀ i, (u i).r+k=m → (u i).sourceE.Nonempty → ∀ z, (((u i).piece c c.L).map ⁻¹' {z}).encard ≤ N)
    (y : E k) : (p.map ⁻¹' {y}).encard ≤ (↑(n*N) : ℕ∞) := by
  let A (i : Fin n) : Set p.source := Subtype.val ⁻¹' (u i).sourceE
  have hs (i) : (u i).sourceE ⊆ p.source := hu.symm ▸ subset_iUnion (fun j => (u j).sourceE) i
  have hc (i) : IsLocallyClosed (A i) := (u i).sourceE_locClosed.preimage continuous_subtype_val
  have hh (x : p.source) : ∃ i, x ∈ A i := by
    obtain ⟨i,hi⟩ := mem_iUnion.mp (show x.val ∈ ⋃ i, (u i).sourceE from hu ▸ x.prop)
    exact ⟨i,hi⟩
  have hd := dense_interiors A hc hh
  apply ENat.forall_natCast_le_iff_le.mp
  intro w hw
  obtain ⟨z,hz⟩ := sample_interior (map_continuous c) (c.openMap hlt)
    (isOpen_iUnion fun _ => isOpen_interior) hd hw
  have hsmall (i : Fin n) : (interior (A i) ∩ p.map ⁻¹' {z}).encard ≤ N := by
    rcases (interior (A i)).eq_empty_or_nonempty with he | ⟨x,hx⟩
    · simp [he]
    have he := (u i).interior_dimension c (hs i) hx
    have hx' := interior_subset hx
    have h' := h i he ⟨x.val,hx'⟩ z
    exact (encard_mono (inter_subset_inter_left _ interior_subset)).trans (((u i).cover_fiber c z).trans h')
  rw [iUnion_inter] at hz
  refine hz.trans ((encard_iUnion_le_of_fintype _).trans ?_)
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hsmall i)

include c in
theorem BarrierCover.pieces {a : ℕ → ℕ} (ha : BarrierCover a) :
    ∃ n ≤ (D+2)^a m, ∃ c : Fin n → Patch m ((D+2)^(a m+1)),
      p.source = ⋃ i, (c i).sourceE ∧ ∀ i, Barrier ((D+2)^(a m+1)) (c i).source := by
  obtain ⟨n,hn,T,hT,hB⟩ := ha _ _ _ (flat_cost c.piece_cost)
  have he : (D+2)^a m ≤ (D+2)^(a m+1) := Nat.pow_le_pow_right (by omega) (by omega)
  refine ⟨n,hn,fun i => (T i).raise he,?_,fun i => (hB i).mono he⟩
  change p.source = ⋃ i, coords ⁻¹' (T i).source
  rw [← preimage_iUnion,← hT]
  rfl

end
end SharpLN.SmoothSA
