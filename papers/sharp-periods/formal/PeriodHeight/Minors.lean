module

public import PeriodHeight.Good
public import Mathlib.LinearAlgebra.Matrix.Adjugate

@[expose] public section

/-!
# Arithmetic bounds for rectangular matrices and square minors
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Height

open scoped BigOperators

open SharpPeriods.Connection Finset MvPolynomial Matrix

variable {n d e a b : ℕ} {ι κ τ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]

def Entries (M : Matrix ι κ (Poly n)) (d a : ℕ) := ∀ i j, Good (M i j) d a

namespace Entries

omit [Fintype ι] [DecidableEq ι] in
theorem mul {A : Matrix ι κ (Poly n)} {B : Matrix κ τ (Poly n)} (h : Entries A d a)
    (g : Entries B e b) : Entries (A*B) (d+e) (Fintype.card κ * (a*b)) :=
  fun i j => Good.sum univ fun k _ => (h i k).mul (g k j)

omit [Fintype ι] [DecidableEq ι] [Fintype κ] in
theorem transpose {A : Matrix ι κ (Poly n)} (h : Entries A d a) :
    Entries A.transpose d a := fun i j => h j i

variable {A : Matrix ι ι (Poly n)}

def minor (r a : ℕ) := r.factorial * (a+1)^r

theorem det_raw (h : Entries A d a) :
    Good A.det (Fintype.card ι * d) ((Fintype.card ι).factorial * a^Fintype.card ι) := by
  rw [Matrix.det_apply]
  have hf (t : Equiv.Perm ι) :
      Good (Equiv.Perm.sign t • ∏ i, A (t i) i) (Fintype.card ι*d) (a^Fintype.card ι) := by
    have hh := Good.prod univ (fun i _ => h (t i) i)
    rcases Int.units_eq_one_or (Equiv.Perm.sign t) with ht | ht
    · simpa [ht] using hh
    · simpa [ht] using hh.neg
  simpa only [card_univ, Fintype.card_perm] using Good.sum univ (fun t _ => hf t)

theorem det (h : Entries A d a) :
    Good A.det (Fintype.card ι * d) (minor (Fintype.card ι) a) :=
  det_raw (fun i j => (h i j).mono le_rfl (Nat.le_succ _))

theorem adjugate (h : Entries A d a) :
    Entries A.adjugate (Fintype.card ι * d) (minor (Fintype.card ι) a) := by
  intro i j
  rw [Matrix.adjugate_apply]
  refine det_raw (fun k l => ?_)
  by_cases he : k = j
  · subst k
    simp only [Matrix.updateRow_self, Pi.single_apply]
    exact Good.indicator _ (Good.one.mono (Nat.zero_le _) (by omega))
  · rw [Matrix.updateRow_ne he]
    exact (h k l).mono le_rfl (Nat.le_succ _)

end Entries

end SharpPeriods.Height
