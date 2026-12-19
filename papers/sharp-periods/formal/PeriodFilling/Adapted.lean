module

public import PeriodFilling.Absolute

@[expose] public section

/-!
# A simplex and all its faces in a common triangulation
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Filling

open Set Cycles Cycles.Chains Cycles.Transport

open Transport.Flags

variable {α : Type} [Fintype α] {n : ℕ}

def zeroFace (i : Fin (n+1)) : Set (Delta n) := {x | x.weights i = 0}

theorem front_injective (i : Fin (n+2)) : Function.Injective (front i) := by
  intro x y he
  ext j
  rw [← front_other i x j,he,front_other]

theorem range_front (i : Fin (n+2)) : range (front i) = zeroFace i := by
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    exact front_self _ _
  · intro hx
    have hs := x.total_of_fintype
    rw [Fin.sum_univ_succAbove _ i,show x.weights i = 0 from hx,zero_add] at hs
    let y := baryPoint (fun j => x.weights (i.succAbove j)) (fun j => x.weights_nonneg _) hs
    refine ⟨y,?_⟩
    ext j
    refine i.succAboveCases ?_ (fun k => ?_) j
    · exact (front_self _ _).trans hx.symm
    · rw [front_other]; simp [y]

theorem front_image (i : Fin (n+2)) (j : Fin (n+1)) :
    front i '' zeroFace j = zeroFace i ∩ zeroFace (i.succAbove j) := by
  rw [← range_front i]
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨mem_range_self _,(front_other i y j).trans hy⟩
  · rintro ⟨⟨y,rfl⟩,hy⟩
    exact ⟨y,(front_other i y j).symm.trans hy,rfl⟩

/-- Each codimension-one face has a subcomplex as its image. -/
structure Adapted (σ : Simp (Vector α) n) : Prop where
  injective : Function.Injective σ
  std : range σ ⊆ Transport.Flags.std α
  domain : Downward (range σ)
  faces : ∀ i, Downward (σ '' zeroFace i)

theorem Adapted.face {σ : Simp (Vector α) (n+1)} (h : Adapted σ) (i : Fin (n+2)) :
    Adapted (Chains.face σ i) := by
  refine ⟨h.injective.comp (front_injective _),fun _ ⟨x,hx⟩ => h.std ⟨front i x,hx⟩,?_,?_⟩
  · change Downward (range (σ ∘ front i))
    rw [range_comp,range_front]
    exact h.faces i
  · intro j
    change Downward ((σ ∘ front i) '' zeroFace j)
    rw [image_comp,front_image,image_inter h.injective]
    exact fun x hx y hy hh => ⟨h.faces _ x hx.1 y hy hh,h.faces _ x hx.2 y hy hh⟩

theorem Adapted.point {σ : Simp (Vector α) 0} (h : Adapted σ) : σ ∈ geometric α 0 := by
  let x := σ (.single 0)
  have hx : x ∈ Transport.Flags.std α := h.std (mem_range_self _)
  obtain ⟨i,hi,_⟩ := round_eq hx
  obtain ⟨z,hz⟩ := h.domain x (mem_range_self _) (rounded x) (round_std hx) (near_round hx (near_self hx))
  refine ⟨fun _ => i,?_⟩
  apply ContinuousMap.ext
  intro y
  rw [Subsingleton.elim y (.single 0),affine_single]
  exact (hz.trans hi).symm.trans (congrArg σ (Subsingleton.elim z _))

end SharpPeriods.Filling
