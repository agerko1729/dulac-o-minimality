module

public import PeriodHeight.Operations
public import PeriodFlat.Restore

@[expose] public section

/-!
# Integer bounds for the matrices in a reduction step
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Height

open scoped BigOperators

open SharpPeriods.Connection Finset MvPolynomial Flat

variable {n a b d r : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

def Tall (M : Mat n ι) (h : ℕ) := ∀ i j, Bound (M i j) h

namespace Tall

variable {A B : Mat n ι}

section

omit [Fintype ι] [DecidableEq ι]

theorem mono (h : Tall A a) (he : a ≤ b) : Tall A b := fun i j => (h i j).mono he

theorem add (h : Tall A a) (g : Tall B b) : Tall (A+B) (a+b) :=
  fun i j => (h i j).add (g i j)

theorem sub (h : Tall A a) (g : Tall B b) : Tall (A-B) (a+b) :=
  fun i j => (h i j).sub (g i j)

theorem scale {p : Poly n} (h : Tall A a) (g : Bound p b) : Tall (p • A) (b*a) :=
  fun i j => g.mul (h i j)

theorem deriv (h : Tall A a) (hg : Flat.Small A d) (k : Fin n) :
    Tall (pd k A) (d*a) := fun i j => (h i j).derivative (hg i j) k

end

omit [DecidableEq ι] in
theorem mul (h : Tall A a) (g : Tall B b) (hr : Fintype.card ι ≤ r) :
    Tall (A*B) (r*(a*b)) :=
  fun i j => (Bound.sum univ fun k _ => (h i k).mul (g k j)).mono (Nat.mul_le_mul_right _ hr)

omit [Fintype ι] in
theorem trim (h : Tall A a) (s : Finset ι) : Tall (Flat.trim s A) a := by
  intro i j
  change Bound (if i ∈ s then _ else _) _
  split
  · exact h i j
  · exact Bound.zero a

omit [Fintype ι] in
theorem restore (h : Tall A a) (i j : ι) : Tall (Flat.restore A i j) (a+a) := by
  intro u v
  unfold Flat.restore
  simp only [Matrix.of_apply]
  apply Bound.sub
  · split <;> first | exact h i j | exact Bound.zero a
  · split <;> first | exact h i v | exact Bound.zero a

end Tall

def Arithmetic {n : ℕ} {ι : Type} (D : Flat.Data n ι) (h : ℕ) : Prop :=
  Bound D.den h ∧ ∀ j i k, Bound (D.num j i k) h

theorem Arithmetic.mono {n : ℕ} {ι : Type} {D : Flat.Data n ι} {h k : ℕ} (hd : Arithmetic D h)
    (hk : h ≤ k) : Arithmetic D k :=
  ⟨hd.1.mono hk, fun j i u => (hd.2 j i u).mono hk⟩


end SharpPeriods.Height
