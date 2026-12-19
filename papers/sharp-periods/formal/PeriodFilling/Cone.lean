module

public import PeriodFilling.Tip

@[expose] public section

/-!
# Pricing cones and facets in the chart coordinates
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Filling

open SharpLN.LN Set MeasureTheory Boxes Cycles Cycles.Chains Cycles.Transport Cycles.Transport.Flags
open Triangulating (lin_comp)
open Elementary
open Volumes hiding Fits
open scoped Classical

variable {p n k : ℕ} {N : Budget} {α : Type} [Fintype α] {X : Type} [TopologicalSpace X]
  {f : X → Vector α} {σ : Simp X n}

theorem tip_project (a : Vector α) {x : RealSpace k → RealSpace (n+2)}
    {y : RealSpace k → Vector α} (hx : LinearSlot x) (hy : LinearSlot y)
    (h : Priced N p (f ∘ σ)) (hk : k+(n+1)+Fintype.card α ≤ 16*(N.dimension+1)) :
    Low N (p+11) (fun z => ∃ u v, relation (f ∘ σ) u v ∧ tip a (x z) (y z) u v) := by
  let j := Fintype.card (Fin (n+1))
  have hj : j = n+1 := Fintype.card_fin _
  have hl : k+j+Fintype.card α ≤ 16*(N.dimension+1) := by rwa [hj]
  apply hide (p := p+8) (show k+j ≤ _ by omega)
  apply hide (p := p+5) hl
  let h₁ := Copy.left k j
  let h₂ := Copy.left (k+j) (Fintype.card α)
  have hu := (variable_slot k (Fin (n+1))).pre h₂
  have hv := variable_slot (k+j) α
  exact ((h.test hu hv).widen (by omega : p ≤ p+4)).both
    (tip_low a ((hx.pre h₁).pre h₂) ((hy.pre h₁).pre h₂) hu hv)

theorem priced_cone [Segments X] (hf : ∀ t x y, f (line t x y) = (1-t.val) • f x + t.val • f y)
    (h : Priced N p (f ∘ σ)) (hn : Short N (n+2)) (ha : Short N (Fintype.card α)) (a : X) :
    Priced N (p+11) (f ∘ cone a σ) := by
  apply Binary.of_number
  have hk : Fintype.card (Fin (n+2)) + Fintype.card α + (n+1) + Fintype.card α ≤ 16*(N.dimension+1) := by
    rw [Fintype.card_fin]
    unfold Short at hn ha
    omega
  exact (tip_project (f a) (left_linear (Fin (n+2)) α) (right_linear (Fin (n+2)) α) h hk).iff
    (fun _ => tip_iff hf a _ _)

theorem front_price (i : Fin (n+2)) (hn : Short N (n+1)) :
    Priced N (p+3) (coordinates (n+1) ∘ front i) :=
  flat_price ((flat_id (n+1)).faces i) (hn.fits p)

theorem priced_facet {τ : Simp X (n+1)} (h : Priced N p (f ∘ τ))
    (hn : Short N (n+2)) (ha : Short N (Fintype.card α)) (i : Fin (n+2)) :
    Priced N (p+8) (f ∘ face τ i) := by
  have hm := hn.down (Nat.le_succ (n+1))
  exact Priced.comp (h.widen (by omega : p ≤ p+3)) (front_price i hm) hm hn ha
end SharpPeriods.Filling
