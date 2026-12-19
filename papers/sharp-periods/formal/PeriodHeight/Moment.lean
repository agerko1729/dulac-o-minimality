module

public import PeriodHeight.Divergence
public import PeriodFlat.Coordinates

@[expose] public section

/-!
# The differentiated moment in the original coefficient coordinates

A single integer polynomial of controlled degree and height
clears all the moment derivatives.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Height

open scoped BigOperators

open SharpPeriods.Connection Finset MvPolynomial Volumes Flat.Volume

variable {m d q n l : ℕ}

theorem row_derivative (f : Slot m d q → Fin n) (j : Slot m d q) (e : States m d q) :
    ∃ L : States m d q → Poly n,
      (∀ k, Good (L k) (deg m d q) (rowSize m d q)) ∧
      ∀ x, eval x (minorPoly f) ≠ 0 → Transport.Boundary (read f x) →
        eval x (den f) * fderiv ℝ (fun z => Transport.pmoment z (mon e)) (read f x) (direction j) =
          ∑ k, eval x (L k) * vector (read f x) k := by
  obtain ⟨t, i, ht⟩ := shift j e
  refine ⟨row f t i, row_good f t i, fun x hx hb => ?_⟩
  let T := based f x hx
  have hs : read f x ∈ T.regular := based_regular f x hx
  have he := move_equation f x t i
  rw [← ht] at he
  rw [weighted_derivative T hs hb he]
  simp only [row_eval]
  exact linear_expand _ (move_degree f x t i) (Transport.functional T.unit_fields hs hb)

abbrev idx (m d l : ℕ) := index m d l

theorem decoded (x : Space m d l) : read (idx m d l) x = decode x := rfl

def denom (m d l : ℕ) := den (idx m d l)

theorem minor_at {x : Space m d l} (h : eval x (denom m d l) ≠ 0) :
    eval x (minorPoly (idx m d l)) ≠ 0 := by
  rw [denom, den, map_mul] at h
  exact right_ne_zero_of_mul h

variable {x : Space m d l} (hx : eval x (denom m d l) ≠ 0) (hb : Transport.Boundary (decode x))

include hx hb in
theorem moment_diff (i : J m d l) :
    HasFDerivAt (fun z => moments z i)
      ((fderiv ℝ (fun w => Transport.pmoment w (mon ((number m d l).symm i))) (decode x)).comp
        (reading m d l)) x := by
  let T := based _ x (minor_at hx)
  have hs : decode x ∈ T.regular := based_regular _ x (minor_at hx)
  exact ((T.derivative hs hb _).1.hasFDerivAt).comp x (reading m d l).hasFDerivAt

theorem moment_row (j : Fin (arity m d l)) (i : J m d l) :
    ∃ L : J m d l → Poly (arity m d l),
      (∀ k, Good (L k) (deg m d (l+2)) (rowSize m d (l+2))) ∧
      ∀ x, eval x (denom m d l) ≠ 0 → Transport.Boundary (decode x) →
        eval x (denom m d l) * Flat.dv j moments x i = ∑ k, eval x (L k) * moments x k := by
  obtain ⟨L, hL, he⟩ := row_derivative (idx m d l) ((index m d l).symm j) ((number m d l).symm i)
  refine ⟨L ∘ (number m d l).symm, fun k => hL _, fun x hx hb => ?_⟩
  have hh := he x (minor_at hx) hb
  rw [decoded] at hh
  unfold Flat.dv Transport.dir
  rw [(moment_diff hx hb i).fderiv, ContinuousLinearMap.comp_apply, reading_dir, denom, hh]
  symm
  exact (number m d l).symm.sum_comp (fun k => eval x (L k) * vector (decode x) k)

end SharpPeriods.Height
