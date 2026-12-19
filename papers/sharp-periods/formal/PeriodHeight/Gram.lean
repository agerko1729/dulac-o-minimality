module

public import PeriodHeight.Minors
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section

/-!
# A right inverse over a real principal open

Using the Gram matrix keeps integer coefficients and works
at every real point of full row rank. No specialized inverse
or choice of a maximal nonsingular minor enters the coefficients.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Height

open scoped BigOperators

open SharpPeriods.Connection Finset MvPolynomial Matrix

variable {n d a : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
  (A : Matrix ι κ (Poly n))

def gram := A * A.transpose

def divider := (gram A).det

def right := A.transpose * (gram A).adjugate

theorem right_mul : A * right A = divider A • 1 := by
  rw [right, ← Matrix.mul_assoc, ← gram, Matrix.mul_adjugate]
  rfl

def detCap (r t a : ℕ) := Entries.minor r (t*(a*a))

def rightCap (r t a : ℕ) := r*(a*detCap r t a)

variable {A}

theorem divider_bound (h : Entries A d a) :
    Good (divider A) (Fintype.card ι*(d+d)) (detCap (Fintype.card ι) (Fintype.card κ) a) :=
  (h.mul h.transpose).det

theorem right_bound (h : Entries A d a) :
    Entries (right A) (d+Fintype.card ι*(d+d)) (rightCap (Fintype.card ι) (Fintype.card κ) a) :=
  h.transpose.mul (h.mul h.transpose).adjugate

theorem divider_ne {x : Flat.Point n} (h : Function.Surjective (A.map (eval x)).mulVec) :
    eval x (divider A) ≠ 0 := by
  let M := A.map (eval x)
  have hr : M.rank = Fintype.card ι := Matrix.mulVec_surjective_iff_rank_eq_card.mp h
  have hs : Function.Surjective (M*M.transpose).mulVec :=
    Matrix.mulVec_surjective_iff_rank_eq_card.mpr ((Matrix.rank_self_mul_transpose M).trans hr)
  have hu := Matrix.mulVec_surjective_iff_isUnit.mp hs
  have hn := (Matrix.isUnit_iff_isUnit_det _).mp hu
  rw [divider, RingHom.map_det]
  change ((A*A.transpose).map (eval x)).det ≠ 0
  rw [Matrix.map_mul]
  exact hn.ne_zero

variable (A)

theorem eval_right (x : Flat.Point n) (i j : ι) :
    ∑ b, eval x (A i b) * eval x (right A b j) = if i = j then eval x (divider A) else 0 := by
  have ht := congrArg (fun M : Matrix ι ι (Poly n) => eval x (M i j)) (right_mul A)
  simpa only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, map_sum, map_mul,
    mul_ite, mul_one, mul_zero, apply_ite, map_zero] using ht

end SharpPeriods.Height
