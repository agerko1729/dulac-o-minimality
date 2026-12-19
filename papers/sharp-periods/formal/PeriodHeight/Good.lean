module

public import PeriodHeight.Operations

@[expose] public section

/-!
# Separate degree and coefficient estimates
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Height

open scoped BigOperators

open SharpPeriods.Connection Finset MvPolynomial

variable {n d e a b : ℕ}

def Good (p : Poly n) (d a : ℕ) := p.totalDegree ≤ d ∧ Bound p a

namespace Good

variable {p q : Poly n}

theorem mono (h : Good p d a) (he : d ≤ e) (hg : a ≤ b) : Good p e b :=
  ⟨h.1.trans he, h.2.mono hg⟩

theorem zero (d a : ℕ) : Good (0 : Poly n) d a := ⟨by simp, Bound.zero a⟩

theorem one : Good (1 : Poly n) 0 1 := ⟨by simp, Bound.one⟩

theorem coord (i : Fin n) : Good (X i) 1 1 := ⟨by simp, Bound.coord i⟩

theorem num (a : ℕ) : Good (C (a : ℝ) : Poly n) 0 a := ⟨by rw [totalDegree_C], Bound.num a⟩

theorem neg (h : Good p d a) : Good (-p) d a :=
  ⟨by simpa only [totalDegree_neg] using h.1, h.2.neg⟩

theorem mul (h : Good p d a) (g : Good q e b) : Good (p*q) (d+e) (a*b) :=
  ⟨(totalDegree_mul p q).trans (Nat.add_le_add h.1 g.1), h.2.mul g.2⟩

theorem add (h : Good p d a) (g : Good q d b) : Good (p+q) d (a+b) :=
  ⟨(totalDegree_add p q).trans (max_le h.1 g.1), h.2.add g.2⟩

variable {ι : Type*} {u : ι → Poly n} (s : Finset ι)

theorem sum (h : ∀ i ∈ s, Good (u i) d a) :
    Good (∑ i ∈ s, u i) d (s.card*a) :=
  ⟨totalDegree_finsetSum_le (fun i hi => (h i hi).1), Bound.sum _ fun i hi => (h i hi).2⟩

theorem prod (h : ∀ i ∈ s, Good (u i) d a) :
    Good (∏ i ∈ s, u i) (s.card*d) (a^s.card) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one (n := n)
  | @insert i s hi ih =>
    simpa only [prod_insert hi, card_insert_of_notMem hi, pow_succ', Nat.succ_mul, add_comm] using
      (h i (mem_insert_self ..)).mul (ih (fun j hj => h j (mem_insert_of_mem hj)))

theorem indicator (P : Prop) [Decidable P] (h : Good p d a) :
    Good (if P then p else 0) d a :=
  by split <;> first | exact h | exact zero _ _

end Good

end SharpPeriods.Height
