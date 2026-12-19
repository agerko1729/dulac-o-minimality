module

public import PeriodElimination.Tower
public import PeriodElimination.Cauchy
public import PeriodHeight.Count

@[expose] public section

/-!
# A bounded witness for quantified real sign formulas

Only one coordinate needs to remain free. The other coordinates
may be quantified in any order, with arbitrary Boolean operations.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Elimination

open scoped BigOperators

open SharpLN.Delineation SharpPeriods.Height Finset SharpLN SharpLN.LN SharpPeriods.Boxes Set

def threshold (N D : ℕ) :=
  let b := 4 * Delineation.price N D + 8
  cap (b + D) b (12 * N) + 1

variable {N D : ℕ} {f : SignFormula N 1}

theorem tail (hN : 1 ≤ N) (hs : ListBound f.tests D) (hu : Heights f.tests D)
    {x y : ℝ} (hx : threshold N D ≤ x) (hy : threshold N D ≤ y) :
    (fun _ => x) ∈ f.realize ↔ (fun _ => y) ∈ f.realize := by
  let b := 4 * Delineation.price N D + 8
  have hv : Valid (b+D) b := ⟨by unfold b; omega,by omega⟩
  obtain ⟨T,ht,hm⟩ := build f.tests hs (hu.mono (Nat.le_add_left D b)) hv le_rfl
  apply T.invariant f ht
  intro p hp
  apply tail_sign ((hm 1 hN).2 p hp)
  · simpa only [threshold,Nat.cast_add,Nat.cast_one] using hx
  · simpa only [threshold,Nat.cast_add,Nat.cast_one] using hy

theorem witness (hN : 1 ≤ N) (hs : ListBound f.tests D) (hu : Heights f.tests D)
    {x : ℝ} (hx : (fun _ => x) ∈ f.realize) :
    (fun _ => min x (threshold N D : ℝ)) ∈ f.realize := by
  rcases le_total x (threshold N D) with h | h
  · rwa [min_eq_left h]
  · rw [min_eq_right h]
    exact (tail hN hs hu h le_rfl).mp hx

end SharpPeriods.Elimination
