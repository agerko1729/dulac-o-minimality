module

public import PeriodTriangulation.Pair
public import PeriodTriangulation.Collect
public import PeriodCycles.Realization

@[expose] public section

/-!
# The realization graph in the original coordinates

The full open-face model and the slot piece are
tested explicitly, even for an empty fiber.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Triangulating

open SharpLN.LN Set MeasureTheory Boxes Cycles Cycles.Size
open Volumes hiding Fits
open Cycles.Transport.Flags Cycles.Chains
open scoped Classical

open Transport

namespace Trivialization

variable {a m N j : ℕ} {X : Type} [TopologicalSpace X]
  {B : Bundle (RealSpace a) X} {W : Set (RealSpace a)} {F : Frame X m} {C : Chart W m}
  (T : Trivialization F B C) (G : C.Description N j)

def realize (z : RealSpace (a+C.dim)) : RealSpace m :=
  if h : initial z ∈ W ∧ suffix z ∈ T.model then F.map (T.run (⟨_,h.1⟩,⟨_,h.2⟩)) else 0

theorem realize_eq (t : W) (x : T.model) :
    T.realize (Fin.append t.val x.val) = F.map (T.run (t,x)) := by
  unfold realize
  simp only [initial_append,suffix_append,t.2,x.2,and_self,dite_true]

theorem reads (t : W) (x : T.model) (y : RealSpace m) :
    G.test t.val (C.vector x.val) (pack y) ↔ y = F.map (T.run (t,x)) := by
  have he : pack (F.map (T.run (t,x))) = C.map (t,T.lift x) := T.run_raw (t,x)
  rw [G.computes]
  constructor
  · rintro ⟨_,h⟩
    exact (pack_embedding m).injective (h.symm.trans he.symm)
  · intro h
    rw [h]
    exact ⟨(T.lift x).2,he.symm⟩

theorem model_low {n : ℕ} {x : RealSpace n → RealSpace C.dim} (hx : ∀ i, Rep (fun z => x z i) 1)
    (hv : Fits N j C.dim) : Low N (j+3) (fun z => x z ∈ T.model) := by
  change Low _ _ (fun z => x z ∈ unionFaces (C.parts T.point _))
  rw [C.parts_eq T.domain]
  have h := support_low (fun i => hx (C.number i)) ((C.sheet_sub T.point _).trans C.sub)
    (C.sheet_saturated T.domain T.point) hv
  exact h

include G in
theorem graph (hW : Low N j (· ∈ W)) (hn : Fits N j (a+m)) :
    Signs (mapGraph (box W T.model) T.realize) (height N (j+8)) := by
  have hl := Copy.left (a+C.dim) m
  have ht := (Copy.left a C.dim).comp hl
  have hx := (Copy.right a C.dim).comp hl
  have hy := Copy.right (a+C.dim) m
  have h₁ := ((hW.copy ht).widen (by omega : j ≤ j+3)).both (T.model_low (Rep.coordinate hx) G.size)
  have hN : Fits N (j+1) ((a+C.dim)+m) := by
    rw [show (a+C.dim)+m = a+m+C.dim by omega]
    exact fits_add hn G.size
  have hm : Fits N (j+1) m := (Nat.le_add_left _ _).trans hN
  have h₂ := (G.widen (Nat.le_succ _)).pull_pack (ht.poly le_rfl)
    (fun i => Rep.coordinate hx (C.number i)) (hy.poly le_rfl) hm hN
  have h := (h₁.widen (by omega : j+4 ≤ j+7)).both h₂
  change Low _ _ (· ∈ mapGraph (box W T.model) T.realize)
  refine h.iff (fun z => ?_)
  change ((initial (initial z) ∈ W ∧ suffix (initial z) ∈ T.model) ∧
    G.test (initial (initial z)) (C.vector (suffix (initial z))) (pack (suffix z))) ↔
      initial z ∈ box W T.model ∧ suffix z = T.realize (initial z)
  refine and_congr_right (fun hh => ?_)
  have he := T.realize_eq ⟨_,hh.1⟩ ⟨_,hh.2⟩
  simp only [append_split] at he
  rw [he]
  exact T.reads G ⟨_,hh.1⟩ ⟨_,hh.2⟩ _

def realization (hW : Low N j (· ∈ W)) (hn : Fits N j (a+m))
    (hr : C.Respects (F.image B.boundary))
    (hc : IsClosed {x : B.space T.point.val | x.val ∈ B.boundary T.point.val}) :
    (T.triangulation hr hc).Realization m (height N (j+8)) where
  coordinates := F.map
  source := T.model
  contains := Subset.rfl
  map := T.realize
  graph := T.graph G hW hn
  agrees t ht x := T.realize_eq ⟨t,ht⟩ x

end Trivialization


end SharpPeriods.Triangulating
