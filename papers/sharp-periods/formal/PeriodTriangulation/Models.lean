module

public import PeriodTriangulation.Hardt

@[expose] public section

/-!
# The geometric format of a pair

Include a semialgebraic guard on the slots.
Only parameters in this guard need to have
a relatively closed boundary.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Triangulating

open SharpLN.LN Set MeasureTheory Boxes Cycles Cycles.Size
open Volumes hiding Fits
open Cycles.Transport.Flags Cycles.Chains
open scoped Classical

open Transport SharpLN.Delineation

variable {a m N : ℕ} {X : Type} [TopologicalSpace X]
  {B : Bundle (RealSpace a) X} {U : Set (RealSpace a)} {F : Frame X m}

def slotIndex (N : ℕ) := slotsDepth 0 N + 1

def geometry (N : ℕ) := height N (slotIndex N+8)

theorem geometry_large (N : ℕ) : N ≤ geometry N := (Fits.start le_rfl).widen (Nat.zero_le _)

theorem geometry_mono : Monotone geometry := by
  intro x y h
  have he : slotIndex x + 8 ≤ slotIndex y + 8 := by unfold slotIndex slotsDepth depth; omega
  exact ((Size.monotone _) h).trans ((fits_height y _).widen he)

theorem geometry_primrec : Primrec geometry := by
  have he : Primrec (fun N : ℕ => 55*N+19) :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp (.const _) .id) (.const _)
  have h : Primrec (fun N => slotIndex N + 8) := he.of_eq (by
    intro i; unfold slotIndex slotsDepth depth; omega)
  exact Primrec.nat_iterate h (Primrec.nat_add.comp (.const _) .id) (levelZero_primrec.comp₂ .right)

theorem geometry_cap (N : ℕ) : geometry N ≤ periodFormat (55*N) := by
  have hn : N ≤ 55*N := by omega
  have he := (Size.monotone (slotIndex N+8)) hn
  exact he.trans ((fits_height (55*N) _).cap (by unfold slotIndex slotsDepth depth; omega))

def Models (F : Frame X m) (B : Bundle (RealSpace a) X) (U : Set (RealSpace a)) (N : ℕ) : Prop :=
  ∃ s : Finset (RPoly a), ListBound s (geometry N) ∧
    ∀ t ∈ U, let W := region s (signature s t)
      W ⊆ U ∧ ∃ T : Triangulation B W, T.vertices ≤ geometry N ∧ T.product.Joint ∧
        ∃ R : T.Realization m (geometry N), R.coordinates = F.map

theorem models (h : a+m ≤ N) (hB : Signs (F.incidence B.locus) N)
    (hD : Signs (F.incidence B.boundary) N) (hU : Signs U N)
    (hc : ∀ t ∈ U, IsClosed {x : B.space t | x.val ∈ B.boundary t}) : Models F B U N := by
  have hn := Fits.start h
  let k := slotsDepth 0 N
  have hk : slotsDepth 0 m ≤ k := by unfold k slotsDepth depth; omega
  let P : Empty → RealSpace a → Set X := Empty.elim
  have hI : Fits N 0 (Fintype.card Empty) := Fits.start (by simp)
  obtain ⟨s,hs,hm⟩ := hardt (P := P) hn hI (Low.of_signs hB (Fits.start le_rfl))
    (Low.of_signs hD (Fits.start le_rfl)) (fun i => i.elim)
  obtain ⟨u,hu,hu'⟩ := hU
  let q := fun b : Bool => if b then s else u
  have hq : ∀ b, ListBound (q b) (height N k) := by
    rintro (_|_)
    · exact hu'.mono ((Fits.start (show N ≤ N from le_rfl)).widen (Nat.zero_le _))
    · exact hs.mono ((fits_height _ _).widen hk)
  obtain ⟨p,hp,he⟩ := collect q hq (by
    rw [Fintype.card_bool]
    exact (Fits.two _).widen (Nat.zero_le _))
  refine ⟨p,hp.mono ((fits_height _ _).widen (by unfold slotIndex k; omega)),fun t ht => ?_⟩
  let W := region p (signature p t)
  have hw : t ∈ W := rfl
  have hy := region_uniform p (signature p t)
  have hs' : W ⊆ U := (hy.mono (he false)).subset hu hw ht
  obtain ⟨L⟩ := hm W ⟨t,hw⟩ (hy.mono (he true))
  let H := hc _ (hs' L.product.point.2)
  let T := L.product.triangulation L.relative H
  have hsmall : slotsDepth 0 m ≤ slotIndex N := le_trans hk (Nat.le_succ _)
  let G := L.description.widen hsmall
  refine ⟨hs',T,G.size.widen (Nat.le_add_right _ _),L.product.triangulation_joint _ _,?_⟩
  exact ⟨L.product.realization G (region_cost hp _) (hn.widen (Nat.zero_le _)) L.relative H,rfl⟩

def PairClaims : Prop :=
  Primrec geometry ∧ Monotone geometry ∧ (∀ N, N ≤ geometry N ∧ geometry N ≤ periodFormat (55*N)) ∧
  ∀ (a m N : ℕ) (X : Type) (_ : TopologicalSpace X) (F : Frame X m) (B : Bundle (RealSpace a) X)
    (U : Set (RealSpace a)), a+m ≤ N → Signs (F.incidence B.locus) N → Signs (F.incidence B.boundary) N →
    Signs U N → (∀ t ∈ U, IsClosed {x : B.space t | x.val ∈ B.boundary t}) → Models F B U N

theorem triangulations_verified : PairClaims :=
  ⟨geometry_primrec,geometry_mono,fun N => ⟨geometry_large N,geometry_cap N⟩,
    fun _ _ _ _ _ _ _ _ => models⟩


end SharpPeriods.Triangulating
