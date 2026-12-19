module

public import PeriodFilling.Pivot
public import PeriodFilling.Geometric

@[expose] public section

/-!
# Filling a boundary carried by a family of short faces
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Filling

open SharpLN.LN Set MeasureTheory Boxes Cycles Cycles.Chains Cycles.Transport Cycles.Transport.Flags
open Triangulating (lin_comp)
open Elementary
open Volumes hiding Fits
open scoped Classical

namespace Atlas

variable {N : Budget} {p q n : ℕ} {X : Type} [TopologicalSpace X] {β : Type}
  {u : X → Vector β} (A : Atlas N p u)

theorem residual {c : Chain A.K n} (hs : c ∈ supports (A.fitsFace n)) (h : Bounds c) :
    c - boundary A.K n (A.correct n c) ∈ supports (pieces A.K n) := by
  let x := mapping (incl A.K) n c
  have hd : sideMap rounded n x = 0 := by
    obtain ⟨b,hb⟩ := h
    unfold x
    rw [← hb,← boundary_mapping]
    exact Recursion.side_boundary _ _ _
  have he : mapping (incl A.K) n (c - boundary A.K n (A.correct n c)) = straightening rounded n x := by
    rw [map_sub,← boundary_mapping,A.correct_eq hs,boundary_connecting]
    change x - (x - _ - sideMap rounded n x) = _
    rw [hd,sub_zero,sub_sub_cancel]
  have ht : straightening rounded n x ∈ supports (geometric A.α n) := by
    refine apply_supported ((straightening rounded n).comp (mapping (incl A.K) n)) (fun σ hσ => ?_) hs
    obtain ⟨_,_,hg⟩ := hσ
    simp only [LinearMap.comp_apply,mapping_atom,straight_atom]
    exact supported_atom (straight_hull hg).1
  exact reflect_mapping (f := incl A.K) Subtype.val_injective (he.symm ▸ ht)

/-- Fill a bounding chain with each term contained in a single
closed simplex. No distance or shrinking parameter occurs. -/
theorem fill_faces [Fintype β] {c : Chain A.K n} (hs : c ∈ supports (A.fitsFace n))
    (hc : Bounds c) (hp : p+3 ≤ q) (h : Cost N q (u ∘ A.map) c)
    (hn : Short N (n+2)) (hb : Short N (Fintype.card β)) :
    ∃ b : Chain A.K (n+1), boundary A.K n b = c ∧ Cost N (q+25*n+28) (u ∘ A.map) b := by
  let w := A.correct n c
  have hw : Cost N (q+25*n+27) (u ∘ A.map) w := by
    refine Cost.apply _ (h.count.widen (show q ≤ q+25*n+26 by omega)) (fun σ hσ => ?_)
    rw [correct,extend_atom]
    exact A.pivot_price (hs hσ) hp (h.test σ hσ) hn hb
  have he : Bounds (c - boundary A.K n w) := by
    obtain ⟨b,hh⟩ := hc
    exact ⟨b-w,by rw [map_sub,hh]⟩
  obtain ⟨b,hb',hh⟩ := finite_fill A.std A.lower (A.residual hs hc) he
  refine ⟨b+w,?_,((A.finite_cost hn hb hb').widen (by omega)).add hw⟩
  rw [map_add,hh]
  exact sub_add_cancel _ _

end Atlas
end SharpPeriods.Filling
