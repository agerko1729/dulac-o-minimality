module

public import PeriodFilling.Window
public import PeriodFilling.Absolute
public import PeriodFilling.Cost

@[expose] public section

/-!
# Finite triangulations with bounded charts on each face
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Filling

open SharpLN.LN Set MeasureTheory Boxes Cycles Cycles.Chains Cycles.Transport Cycles.Transport.Flags
open Triangulating (lin_comp)
open Elementary
open Volumes hiding Fits
open scoped Classical

variable {X : Type} [TopologicalSpace X] {β : Type}

/-- The barycentric core of a triangulation. The graph is tested
on the core only, with no restriction on its description off the
core. Every simplex of the core has a short coordinate chart. -/
structure Atlas (N : Budget) (p : ℕ) (u : X → Vector β) where
  α : Type
  [finite : Fintype α]
  K : Set (Vector α)
  std : K ⊆ Transport.Flags.std α
  lower : Downward K
  faces : Finset (Finset α)
  size : Fits N p faces.card
  short : ∀ F ∈ faces, Short N F.card
  covers : ∀ x ∈ K, support x ∈ faces
  inside : ∀ F ∈ faces, hull F ⊆ K
  map : C(K,X)
  embedding : Topology.IsEmbedding map
  unique : Function.Injective (u ∘ map)
  reflect : ∀ n (c : Chain K n), Bounds (mapping map n c) → Bounds c
  graph : Vector α → Vector β → Prop
  test : Binary N p graph
  value : ∀ (x : K) y, graph x.val y ↔ y = u (map x)

attribute [instance] Atlas.finite

namespace Atlas

variable {N : Budget} {p q n : ℕ} {u : X → Vector β} (A : Atlas N p u) {F : Finset A.α}

/-- Labels are subcomplexes included in the core. -/
structure Respects (P : Set X) : Prop where
  covered : P ⊆ range A.map
  lower : ∀ x y : A.K, A.map x ∈ P → support y.val ⊆ support x.val → A.map y ∈ P

def tile (F : Finset A.α) (w : Vector ↥F) (y : Vector β) :=
  pad F w ∈ hull F ∧ A.graph (pad F w) y

theorem tile_binary (hF : F ∈ A.faces) : Binary N (p+3) (A.tile F) :=
  ⟨fun hu hv => (pad_low hu (A.short F hF)).both ((A.test.test hu.pad hv).widen (Nat.le_add_right _ _))⟩

theorem tile_iff (hF : F ∈ A.faces) (w : Vector ↥F) (x : A.K) :
    A.tile F w (u (A.map x)) ↔ x.val ∈ hull F ∧ w = cut F x.val := by
  constructor
  · rintro ⟨hh,hp⟩
    let z : A.K := ⟨_,A.inside F hF hh⟩
    have he : x = z := A.unique ((A.value z _).mp hp)
    rw [he]
    exact ⟨hh,(cut_pad w).symm⟩
  · rintro ⟨hh,rfl⟩
    rw [tile,pad_cut hh]
    exact ⟨hh,(A.value _ _).mpr rfl⟩

variable [Fintype β]

theorem restrict_price {σ : Simp A.K n} (hF : F ∈ A.faces) (hs : ∀ x, (σ x).val ∈ hull F)
    (h : Priced N q (u ∘ A.map ∘ σ)) (hp : p+3 ≤ q)
    (hn : Short N (n+1)) (hb : Short N (Fintype.card β)) :
    Priced N (q+5) (fun x => cut F (σ x).val) := by
  refine Priced.along h ((A.tile_binary hF).flip.widen hp) (fun x y => ?_) hn hb (by simpa using A.short F hF)
  exact (A.tile_iff hF y _).trans (and_iff_right (hs x))

theorem ambient_price {σ : Simp A.K n} (hF : F ∈ A.faces) (hs : ∀ x, (σ x).val ∈ hull F)
    (h : Priced N q (fun x => cut F (σ x).val)) (hp : p+3 ≤ q)
    (hn : Short N (n+1)) (hb : Short N (Fintype.card β)) :
    Priced N (q+5) (u ∘ A.map ∘ σ) := by
  refine Priced.along h ((A.tile_binary hF).widen hp) (fun x y => ?_) hn (by simpa using A.short F hF) hb
  simp only [tile,pad_cut (hs x),hs x,true_and,Function.comp_apply,A.value]

end Atlas
end SharpPeriods.Filling
