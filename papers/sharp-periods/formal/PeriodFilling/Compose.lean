module

public import PeriodFilling.Binary

@[expose] public section

/-!
# Composition and elimination of a tuple
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Filling

open SharpLN.LN Set MeasureTheory Boxes Cycles Cycles.Chains Cycles.Transport Cycles.Transport.Flags
open Triangulating (lin_comp)
open Elementary
open Volumes hiding Fits
open scoped Classical

variable {k n m p : ℕ} {N : Budget} {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]

theorem variable_slot (k : ℕ) (α : Type) [Fintype α] :
    LinearSlot (fun z : RealSpace (k+Fintype.card α) => vector α (suffix z)) :=
  fun i => Rep.coordinate (Copy.right _ _) (Fintype.equivFin α i)

theorem hide {Q : RealSpace k → Vector α → Prop} (hk : k+Fintype.card α ≤ 16*(N.dimension+1))
    (h : Low N p (fun z : RealSpace (k+Fintype.card α) => Q (initial z) (vector α (suffix z)))) :
    Low N (p+3) (fun z => ∃ x, Q z x) := by
  refine (h.ex hk).iff (fun z => ?_)
  simp only [initial_append,suffix_append]
  exact ⟨fun ⟨_,hy⟩ => ⟨_,hy⟩,fun ⟨x,hx⟩ => ⟨number x,by rwa [vector_number]⟩⟩

theorem Binary.compose {R : Vector α → Vector β → Prop} {Q : Vector β → Vector γ → Prop}
    (h : Binary N p R) (h' : Binary N p Q)
    (ha : Short N (Fintype.card α)) (hb : Short N (Fintype.card β)) (hc : Short N (Fintype.card γ)) :
    Binary N (p+5) (fun x y => ∃ z, R x z ∧ Q z y) := by
  apply Binary.of_number
  let k := Fintype.card α + Fintype.card γ
  apply hide (p := p+2) (by unfold Short at ha hb hc; omega)
  have hu := (left_linear α γ).pre (Copy.left k (Fintype.card β))
  have hv := (right_linear α γ).pre (Copy.left k (Fintype.card β))
  have hw := variable_slot k β
  exact ((h.test hu hw).both (h'.test hw hv)).widen (Nat.le_succ _)

def relation (σ : Delta n → Vector α) (x : RealSpace (n+1)) (y : Vector α) :=
  ∃ z, x = coordinates n z ∧ y = σ z

abbrev Priced (N : Budget) (p : ℕ) (σ : Delta n → Vector α) := Binary N p (relation σ)

theorem Priced.along {σ : Delta n → Vector α} {τ : Delta n → Vector β} {P : Vector α → Vector β → Prop}
    (h : Priced N p σ) (hP : Binary N p P) (he : ∀ x y, P (σ x) y ↔ y = τ x)
    (hn : Short N (n+1)) (ha : Short N (Fintype.card α)) (hb : Short N (Fintype.card β)) :
    Priced N (p+5) τ := by
  have hv := h.compose hP (by simpa using hn) ha hb
  refine hv.of_iff (fun x y => ?_)
  constructor
  · rintro ⟨_,⟨w,hw,rfl⟩,hy⟩
    exact ⟨w,hw,(he _ _).mp hy⟩
  · rintro ⟨w,hw,hy⟩
    exact ⟨_,⟨w,hw,rfl⟩,(he _ _).mpr hy⟩

theorem Priced.comp {σ : Delta n → Vector α} {τ : Delta m → Delta n}
    (h : Priced N p σ) (hτ : Priced N p (coordinates n ∘ τ))
    (hm : Short N (m+1)) (hn : Short N (n+1)) (ha : Short N (Fintype.card α)) :
    Priced N (p+5) (σ ∘ τ) := by
  refine Priced.along hτ h (fun x y => ?_) hm (by simpa using hn) ha
  exact ⟨fun ⟨w,hh,he⟩ => he.trans (congrArg σ ((coordinates_emb n).injective hh.symm)),
    fun he => ⟨_,rfl,he⟩⟩

end SharpPeriods.Filling
