module

public import PeriodTriangulation.Chart
public import PeriodTriangulation.Collect

@[expose] public section

/-!
# The induction on fiber dimension

Require any nonempty parameter subset on which
the slot tests have fixed answers. The graph
description works above the whole subset.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Triangulating

open SharpLN.LN Set MeasureTheory Boxes Cycles Cycles.Size
open Volumes hiding Fits
open Cycles.Transport.Flags Cycles.Chains
open scoped Classical

open SharpLN.Delineation

variable {a m N j : ℕ} {W : Set (RealSpace a)}

def Uniform (s : Finset (RPoly a)) (W : Set (RealSpace a)) : Prop :=
  ∀ x ∈ W, ∀ y ∈ W, Agrees s x y

theorem Uniform.mono {s t : Finset (RPoly a)} (h : Uniform t W) (hs : s ⊆ t) : Uniform s W :=
  fun x hx y hy p hp => h x hx y hy p (hs hp)

theorem Uniform.subset {s : Finset (RPoly a)} (h : Uniform s W)
    {Q : Set (RealSpace a)} (hQ : Decides s Q) {u : RealSpace a} (hu : u ∈ W) (hq : u ∈ Q) : W ⊆ Q :=
  fun z hz => (hQ _ _ (h u hu z hz)).mp hq

def Admits (s : Finset (RPoly (a+m))) (W : Set (RealSpace a)) (N j : ℕ) : Prop :=
  ∃ C : Chart W m, Nonempty (C.Description N j) ∧ ∀ p ∈ s, C.Respects (strictTest p)

def Atlas (m : ℕ) {a : ℕ} (s : Finset (RPoly (a+m))) (N j : ℕ) : Prop :=
  ∃ t : Finset (RPoly a), ListBound t (height N j) ∧
    ∀ W, W.Nonempty → Uniform t W → Admits s W N j

def depth (j m : ℕ) := j + 55*m + 3

namespace Chart

theorem point_unique (x y : std (Fin 1)) : x = y := by
  apply Subtype.ext
  funext i
  have he : i = 0 := Subsingleton.elim _ _
  rw [he]
  simpa only [Fin.sum_univ_one] using x.2.2.trans y.2.2.symm

def point (W : Set (RealSpace a)) : Chart W 0 where
  V := Fin 1
  shape := std (Fin 1)
  sub := Subset.rfl
  down _ _ _ hy _ := hy
  map _ := 0
  continuous := continuous_const
  inj x y h _ := Prod.ext h (point_unique x.2 y.2)
  covers _ _ _ := ⟨⟨vertex 0,vertex_std _⟩,Subsingleton.elim _ _⟩

def point_description (W : Set (RealSpace a)) (N j : ℕ) : (point W).Description N (j+3) where
  size := by
    change Fits _ _ (Fintype.card (Fin 1))
    rw [Fintype.card_fin]
    exact one_le_height _ _
  test _ x _ := x ∈ (point W).shape
  computes _ _ _ := ⟨fun hx => ⟨hx,Subsingleton.elim _ _⟩,fun ⟨hx,_⟩ => hx⟩
  cost _ hx _ := support_low hx (point W).sub (saturated_downward (point W).down) (by
    change Fits _ _ (Fintype.card (Fin 1))
    rw [Fintype.card_fin]
    exact one_le_height _ _)

theorem point_total (x : W × (point W).shape) : (point W).total x = x.1.val := by
  have he : Fin.castAdd 0 = (id : Fin a → Fin a) := rfl
  funext i
  have h := Fin.append_left x.1.val ((point W).map x) i
  rw [he] at h
  exact h

end Chart

theorem atlas_zero {s : Finset (RPoly (a+0))} (hs : ListBound s (height N j)) :
    Atlas 0 s N (depth j 0) := by
  refine ⟨s,hs.mono ((fits_height _ _).widen (by unfold depth; omega)),fun W _ h => ?_⟩
  refine ⟨Chart.point W,⟨Chart.point_description W N j⟩,fun p hp x y _ => ?_⟩
  rw [Chart.point_total,Chart.point_total]
  exact h _ x.1.2 _ y.1.2 p hp


end SharpPeriods.Triangulating
