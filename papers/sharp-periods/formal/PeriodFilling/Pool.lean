module

public import PeriodFilling.Window
public import PeriodElementary.Sparse

@[expose] public section

/-!
# Enumeration of the short flags that occur
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Filling

open SharpLN.LN Set MeasureTheory Boxes Cycles Cycles.Chains Cycles.Transport Cycles.Transport.Flags
open Triangulating (lin_comp)
open Elementary
open Volumes hiding Fits
open scoped Classical

variable {α : Type} [Fintype α] {n k p : ℕ} {N : Budget} {D : Set (Face α)}

def pool (D : Set (Face α)) :=
  Finset.univ.filter (fun F : Finset (Face α) => ∃ x ∈ core D, support x = F)

theorem mem_pool {F : Finset (Face α)} : F ∈ pool D ↔ ∃ x ∈ core D, support x = F := by simp [pool]

theorem pool_inside {F : Finset (Face α)} (h : F ∈ pool D) : hull F ⊆ core D := by
  obtain ⟨x,hx,rfl⟩ := mem_pool.mp h
  exact fun y hy => core_downward D x hx y hy.1 hy.2

theorem domain_faces : D ⊆ Triangulating.faces (unionFaces D) := by
  intro F hF
  have he : support (Flags.center F) = F.val := by ext; simp [Flags.center,(card_pos F).ne']
  exact ⟨_,⟨center_std _,F,hF,he⟩,he⟩

theorem pool_small {F : Finset (Face α)} (h : F ∈ pool D) (hs : Sparse (unionFaces D) k) :
    F.card ≤ k := by
  obtain ⟨x,hx,rfl⟩ := mem_pool.mp h
  exact hs.flags _ (core_mono domain_faces hx)

theorem domain_size (hs : Sparse (unionFaces D) k) (ha : Fits N p (Fintype.card α)) (hk : Short N k) :
    Fits N (p+2) (Fintype.card D) := by
  let f : D → SmallSet α k := fun F => ⟨F.val.val,hs.face (domain_faces F.2)⟩
  have hi : Function.Injective f := fun _ _ he => Subtype.ext (Subtype.ext (congrArg (fun s : SmallSet α k => s.val) he))
  exact (SmallSet.count_fits ha hk.room).down (Fintype.card_le_of_injective _ hi)

theorem pool_count (hs : Sparse (unionFaces D) k) (ha : Fits N p (Fintype.card α)) (hk : Short N k) :
    Fits N (p+4) (pool D).card := by
  let f : SmallSet D k → Finset (Face α) := fun s => s.val.image Subtype.val
  have hu : pool D ⊆ Finset.univ.image f := by
    intro F hF
    have ht : ∀ i ∈ F, i ∈ D := by
      obtain ⟨x,hx,rfl⟩ := mem_pool.mp hF
      exact fun i hi => hx.2.2 i ((mem_support _).mp hi)
    let g : ↥F → D := fun i => ⟨i.val,ht _ i.2⟩
    have hg : (F.attach.image g).card ≤ k :=
      Finset.card_image_le.trans (by simpa using pool_small hF hs)
    refine Finset.mem_image.mpr ⟨⟨F.attach.image g,hg⟩,Finset.mem_univ _,?_⟩
    change (F.attach.image g).image Subtype.val = F
    rw [Finset.image_image]
    change F.attach.image Subtype.val = F
    simp
  have hf := SmallSet.count_fits (domain_size hs ha hk) hk.room
  exact hf.down ((Finset.card_le_card hu).trans Finset.card_image_le)
end SharpPeriods.Filling
