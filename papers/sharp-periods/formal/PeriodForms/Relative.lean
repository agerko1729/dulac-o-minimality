module

public import PeriodForms.Pair
public import PeriodForms.Guard
public import PeriodTriangulation.Input

@[expose] public section

/-!
# Differential identities in rational chart coordinates
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Forms

open scoped BigOperators

open SharpLN.LN SharpPeriods.Boxes SharpPeriods.Cycles SharpPeriods.Stokes Set Triangulating Transport Chains Volumes

variable {a m n : ℕ} {X : Type} [TopologicalSpace X]

theorem range_fiber (F : Frame X m) (B : Bundle (RealSpace a) X) (t : RealSpace a) :
    range (F.fiber B t) = F.map '' B.locus t := by
  ext y
  exact ⟨fun ⟨x,h⟩ => ⟨x.val,x.2,h⟩,fun ⟨x,hx,h⟩ => ⟨⟨x,hx⟩,h⟩⟩

theorem boundary_fiber (F : Frame X m) (B : Bundle (RealSpace a) X) (t : RealSpace a) :
    (F.fiber B t) '' {x | x.val ∈ B.boundary t} = F.map '' boundaryOn B t := by
  ext y
  exact ⟨fun ⟨x,hx,h⟩ => ⟨x.val,⟨x.2,hx⟩,h⟩,fun ⟨x,⟨hx,hb⟩,h⟩ => ⟨⟨x,hx⟩,hb,h⟩⟩

/-- Fiberwise agreement, closedness and the boundary equation, tested only along the loci. -/
structure Identities (S Z : Set (RealSpace m)) (A : Charts m n m) (B : Charts m n.pred m) : Prop where
  cover : A.Covers S
  glue : A.Compatible S
  lowerCover : n ≠ 0 → B.Covers Z
  lowerGlue : n ≠ 0 → B.Compatible Z
  closed : ∀ i, Same (S ∩ A.patch i) (extDeriv (A.localForm i)) 0
  zero : n = 0 → ∀ i, Same (Z ∩ A.patch i) (A.localForm i) 0
  boundary : n ≠ 0 → ∀ i j,
    Same (Z ∩ A.patch i ∩ B.patch j) (A.localForm i) (Stokes.primitive n (B.localForm j))

theorem Identities.cocycle {S Z : Set (RealSpace m)} {A : Charts m n m} {B : Charts m n.pred m}
    (h : Identities S Z A B) (hA : A.Smooth) (hB : n ≠ 0 → B.Smooth) : Cocycle S Z A B :=
  ⟨⟨hA,h.cover,h.glue⟩,fun hn => ⟨hB hn,h.lowerCover hn,h.lowerGlue hn⟩,h.closed,h.zero,h.boundary⟩

theorem Same.empty {ω η : Field n m} : Same ∅ ω η :=
  Same.of_eqOn fun _ h => h.elim

theorem Identities.absolute {S : Set (RealSpace m)} {A : Charts m n m} (B : Charts m n.pred m)
    (hc : A.Covers S) (hg : A.Compatible S)
    (hw : ∀ i, Same (S ∩ A.patch i) (extDeriv (A.localForm i)) 0) : Identities S ∅ A B := by
  refine ⟨hc,hg,fun _ _ hx => hx.elim,?_,hw,?_,?_⟩
  · intro _ i j
    simp only [empty_inter]
    exact Same.empty
  · intro _ i
    simp only [empty_inter]
    exact Same.empty
  · intro _ i j
    simp only [empty_inter]
    exact Same.empty

end SharpPeriods.Forms
