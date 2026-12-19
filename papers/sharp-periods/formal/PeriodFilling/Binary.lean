module

public import PeriodElementary.Power
public import PeriodCycles.Integral

@[expose] public section

/-!
# Sign costs for relations on finite coordinate spaces
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Filling

open SharpLN.LN Set MeasureTheory Boxes Cycles Cycles.Chains Cycles.Transport Cycles.Transport.Flags
open Triangulating (lin_comp)
open Elementary
open Volumes hiding Fits
open scoped Classical

variable {k l p q : ℕ} {N : Budget} {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]

/-- Affine charts use boundedly many coordinates. The full
vertex set can be much larger. -/
def Short (N : Budget) (k : ℕ) := k ≤ N.dimension+2

theorem Short.fits (h : Short N k) (p : ℕ) : Fits N p k :=
  (h.trans (by omega : N.dimension+2 ≤ 2^20+N.dimension+N.tests)).trans (height_ge N p)

theorem Short.room (h : Short N k) : k ≤ room N :=
  (h.trans (by omega : N.dimension+2 ≤ 16*(N.dimension+1))).trans (limit_room N)

theorem Short.down (h : Short N k) (hl : l ≤ k) : Short N l := hl.trans h

def LinearSlot (u : RealSpace k → Vector α) := ∀ i, Rep (fun z => u z i) 1

omit [Fintype α] in
theorem LinearSlot.pre {u : RealSpace k → Vector α} (h : LinearSlot u)
    {v : RealSpace l → RealSpace k} (hv : Copy v) : LinearSlot (u ∘ v) :=
  fun i => lin_comp (h i) (hv.poly le_rfl)

theorem LinearSlot.copy {u : RealSpace k → RealSpace l} (h : Copy u) : LinearSlot u :=
  Rep.coordinate h

theorem LinearSlot.eqv {u v : RealSpace k → Vector α} (hu : LinearSlot u) (hv : LinearSlot v) :
    Low N (p+1) (fun z => u z = v z) :=
  (Low.eqs hu hv (one_le_height N p)).iff (fun _ => funext_iff.symm)

def number (x : Vector α) : RealSpace (Fintype.card α) := x ∘ (Fintype.equivFin α).symm

def vector (α : Type) [Fintype α] (y : RealSpace (Fintype.card α)) := y ∘ Fintype.equivFin α

@[simp] theorem vector_number (x : Vector α) : vector α (number x) = x := by
  ext; simp [vector,number]

def left (α β : Type) [Fintype α] [Fintype β] (x : RealSpace (Fintype.card α + Fintype.card β)) :=
  vector α (initial x)
def right (α β : Type) [Fintype α] [Fintype β] (x : RealSpace (Fintype.card α + Fintype.card β)) :=
  vector β (suffix x)

theorem left_linear (α β : Type) [Fintype α] [Fintype β] : LinearSlot (left α β) :=
  fun i => Rep.coordinate (Copy.left _ _) (Fintype.equivFin α i)

theorem right_linear (α β : Type) [Fintype α] [Fintype β] : LinearSlot (right α β) :=
  fun i => Rep.coordinate (Copy.right _ _) (Fintype.equivFin β i)

/-- Bound the sign descriptions uniformly in all linear
substitutions for the two tuples. -/
structure Binary (N : Budget) (p : ℕ) (R : Vector α → Vector β → Prop) : Prop where
  test : ∀ {k : ℕ} {u : RealSpace k → Vector α} {v : RealSpace k → Vector β},
    LinearSlot u → LinearSlot v → Low N p (fun z => R (u z) (v z))

namespace Binary

variable {R T : Vector α → Vector β → Prop}

omit [Fintype α] [Fintype β] in
theorem widen (h : Binary N p R) (hp : p ≤ q) : Binary N q R :=
  ⟨fun hu hv => (h.test hu hv).widen hp⟩

omit [Fintype α] [Fintype β] in
theorem of_iff (h : Binary N p R) (he : ∀ x y, R x y ↔ T x y) : Binary N p T :=
  ⟨fun hu hv => (h.test hu hv).iff (fun _ => he _ _)⟩

omit [Fintype α] [Fintype β] in
theorem flip (h : Binary N p R) : Binary N p (fun y x => R x y) := ⟨fun hv hu => h.test hu hv⟩

theorem of_number (h : Low N p (fun z => R (left α β z) (right α β z))) : Binary N p R := by
  constructor
  intro k u v hu hv
  have ha : PolyMap (number ∘ u) 1 := Tests.of_rep (fun i => hu ((Fintype.equivFin α).symm i))
  have hb : PolyMap (number ∘ v) 1 := Tests.of_rep (fun i => hv ((Fintype.equivFin β).symm i))
  simpa only [Function.comp_apply,left,right,initial_append,suffix_append,vector_number]
    using h.linear (ha.append hb)

end Binary

end SharpPeriods.Filling
