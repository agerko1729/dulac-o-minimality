module

public import PeriodFilling.Binary

@[expose] public section

/-!
# Counting the support of finite linear combinations
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Filling

open SharpLN.LN Set MeasureTheory Boxes Cycles Cycles.Chains Cycles.Transport Cycles.Transport.Flags
open Triangulating (lin_comp)
open Elementary
open Volumes hiding Fits
open scoped Classical

variable {α β ι : Type} {N : Budget} {p : ℕ}

theorem mapped_count (g : α → β) (c : Free α) : (push g c).support.card ≤ c.support.card := by
  have h : push g c ∈ supports (↑(c.support.image g) : Set β) :=
    supports_push (S := (↑c.support : Set α)) (fun _ hi => Finset.mem_image.mpr ⟨_,hi,rfl⟩) (fun _ hi => hi)
  exact (Finset.card_le_card (fun _ hx => h hx)).trans Finset.card_image_le

theorem faithful_count {g : α → β} (hi : Function.Injective g) (c : Free α) :
    (push g c).support.card = c.support.card := by
  have he : (push g c).support = c.support.image g := Finsupp.mapDomain_support_of_injective hi _
  rw [he,Finset.card_image_of_injective _ hi]

theorem atom_count (a : α) : Fits N p (atom a).support.card := by
  simpa [atom] using (Fits.const (j := p) (B := N) (by decide : 1 ≤ 2^20))

theorem sub_count {c d : Free α} (h : Fits N p c.support.card) (g : Fits N p d.support.card) :
    Fits N (p+1) (c-d).support.card :=
  (fits_add h g).down ((Finset.card_le_card Finsupp.support_sub).trans (Finset.card_union_le _ _))

theorem add_count {c d : Free α} (h : Fits N p c.support.card) (g : Fits N p d.support.card) :
    Fits N (p+1) (c+d).support.card :=
  (fits_add h g).down ((Finset.card_le_card Finsupp.support_add).trans (Finset.card_union_le _ _))

theorem collection_count (s : Finset ι) (f : ι → Finset α) (hs : Fits N p s.card)
    (hf : ∀ i ∈ s, Fits N p (f i).card) : Fits N (p+1) (s.biUnion f).card := by
  refine (fits_mul hs (fits_height _ _)).down (Finset.card_biUnion_le.trans ?_)
  simpa using Finset.sum_le_sum (show ∀ i ∈ s, (f i).card ≤ height N p from hf)

theorem sum_count (s : Finset ι) (f : ι → Free α) (hs : Fits N p s.card)
    (hf : ∀ i ∈ s, Fits N p (f i).support.card) : Fits N (p+1) (∑ i ∈ s, f i).support.card := by
  let T := s.biUnion (fun i => (f i).support)
  have h : ∑ i ∈ s, f i ∈ supports (↑T : Set α) :=
    Submodule.sum_mem _ (fun i hi _ hj => Finset.mem_biUnion.mpr ⟨i,hi,hj⟩)
  exact (collection_count s _ hs hf).down (Finset.card_le_card (fun _ hx => h hx))

theorem smul_count (c : ℂ) {u : Free α} (h : Fits N p u.support.card) :
    Fits N p (c • u).support.card := h.down (Finset.card_le_card Finsupp.support_smul)

theorem apply_count (f : Free α →ₗ[ℂ] Free β) {c : Free α} (hs : Fits N p c.support.card)
    (hf : ∀ i ∈ c.support, Fits N p (f (atom i)).support.card) :
    Fits N (p+1) (f c).support.card := by
  rw [← sum_atoms c,map_sum]
  exact sum_count _ _ hs (fun i hi => by rw [map_smul]; exact smul_count _ (hf i hi))
end SharpPeriods.Filling
