module

public import PeriodHeight.Output
public import PeriodHeight.Matrix
public import PeriodFlat.Volume

@[expose] public section

/-!
# An integer system for every moment in the truncation

The system is written in the real coordinates of the admissible
locus. Its degrees are bounded by twice the row count plus one.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Height

open scoped BigOperators

open SharpPeriods.Connection Finset MvPolynomial Volumes Flat.Volume

variable {m d l : ℕ}

def rawSize (m d l : ℕ) := 2*minorSize m d (l+2) + rowSize m d (l+2)

structure Source (D : Sys m d l) : Prop where
  den_eq : D.den = denom m d l
  degree : D.size (deg m d (l+2))
  height : Arithmetic D (rawSize m d l)
  solution : D.Solution (interior D) moments

theorem source (hd : 0 < d) : ∃ D : Sys m d l, Source D := by
  choose L hg hv using moment_row (m := m) (d := d) (l := l)
  let D : Sys m d l := ⟨denom m d l, den_nonzero (idx m d l) hd, fun j => Matrix.of (L j)⟩
  have hc := den_good (idx m d l)
  refine ⟨D, rfl, ⟨hc.1, fun j i k => (hg j i k).1⟩,
    ⟨hc.2.mono (Nat.le_add_right ..), fun j i k => (hg j i k).2.mono (Nat.le_add_left ..)⟩,
    Set.inter_subset_left, ?_, ?_⟩
  · exact fun x hx i => (moment_diff hx.1 (Transport.admissible_boundary hx.2) i).differentiableAt
  · exact fun x hx j => funext fun i => hv j i x hx.1 (Transport.admissible_boundary hx.2)

theorem deg_le (m d l : ℕ) : deg m d (l+2) ≤ inputSize m d l := by
  have h : keyCount m d (l+2) ≤ pivotSize m d l := rows_le m d (l+2)
  have hk : 2 ≤ power m d l := by
    unfold power limit
    have h' := Nat.le_mul_of_pos_right (2+(l+2)*count m d (l+2))
      (show 0 < 1+2*cutoff m d (l+2) by omega)
    omega
  refine le_trans (b := 2*(pivotSize m d l + 1)) ?_ (Nat.mul_le_mul_right _ hk)
  unfold deg
  omega

end SharpPeriods.Height
