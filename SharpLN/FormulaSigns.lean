module

public import SharpLN.Filtration
public import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Analysis.Real.Sqrt

@[expose] public section

/-!
# Strict polynomial signs and last-coordinate quantification
-/

namespace SharpLN.Formula

open LN Filtration Set MvPolynomial

set_option autoImplicit false

noncomputable section

variable {n F D : ℕ} {A : Assignment}

/-- Quantification over a fresh final real coordinate. -/
def existsLast (X : Set (RealSpace (n+1))) : Set (RealSpace n) :=
  {x | ∃ t : ℝ, Fin.snoc x t ∈ X}

/-- Universal quantification over the same coordinate. -/
def forallLast (X : Set (RealSpace (n+1))) : Set (RealSpace n) :=
  {x | ∀ t : ℝ, Fin.snoc x t ∈ X}

theorem existsLast_eq (X : Set (RealSpace (n+1))) : existsLast X = Fin.init '' X := by
  ext x
  constructor
  · rintro ⟨t, ht⟩
    exact ⟨Fin.snoc x t, ht, Fin.init_snoc _ _⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y (Fin.last n), by simpa using hy⟩

theorem existsLast_cost {X : Set (RealSpace (n+1))} (h : Cost A (n+1) X F D) :
    Cost A n (existsLast X) F D := by rw [existsLast_eq]; exact h.project

theorem forallLast_cost {X : Set (RealSpace (n+1))} (h : Cost A (n+1) X F D) :
    Cost A n (forallLast X) F D := by
  have he : forallLast X = (existsLast Xᶜ)ᶜ := by ext; simp [forallLast, existsLast]
  rw [he]
  exact (existsLast_cost h.compl).compl

/-- Algebraic witness for strict positivity. -/
def positivePoly (p : MvPolynomial (Fin n) ℝ) : MvPolynomial (Fin (n+1)) ℝ :=
  rename Fin.castSucc p * X (Fin.last n)^2 - C 1

theorem positivePoly_degree (p : MvPolynomial (Fin n) ℝ) :
    (positivePoly p).totalDegree ≤ p.totalDegree + 2 := by
  refine (totalDegree_sub_C_le _ _).trans ((totalDegree_mul _ _).trans ?_)
  refine Nat.add_le_add (totalDegree_rename_le _ p) ?_
  simp

theorem positivePoly_eval (p : MvPolynomial (Fin n) ℝ) (x : RealSpace n) (t : ℝ) :
    eval (Fin.snoc x t) (positivePoly p) = eval x p * t^2 - 1 := by
  have he : Fin.snoc x t ∘ Fin.castSucc = x := by funext i; simp
  simp only [positivePoly, eval_sub, eval_mul, eval_rename, he, eval_pow, eval_X,
    Fin.snoc_last, eval_C]

theorem positive_iff (a : ℝ) : 0 < a ↔ ∃ t : ℝ, a * t^2 - 1 = 0 := by
  constructor
  · intro h
    refine ⟨Real.sqrt a⁻¹, ?_⟩
    rw [Real.sq_sqrt (inv_nonneg.mpr h.le), mul_inv_cancel₀ h.ne', sub_self]
  · rintro ⟨t, ht⟩
    by_contra! h
    have hh := mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg t)
    rw [sub_eq_zero.mp ht] at hh
    exact not_le_of_gt zero_lt_one hh

/-- One new variable, two additional degrees, regardless of coefficient size. -/
theorem positive_cost (p : MvPolynomial (Fin n) ℝ) :
    Cost A n {x | 0 < eval x p} (n+1) (p.totalDegree + 2) := by
  have he : {x | 0 < eval x p} = existsLast (zeros (positivePoly p)) := by
    ext x
    simp only [existsLast, mem_ofPred_eq, zeros, positivePoly_eval]
    exact positive_iff _
  rw [he]
  exact (existsLast_cost (Cost.poly _)).enlarge le_rfl (positivePoly_degree p)

theorem negative_cost (p : MvPolynomial (Fin n) ℝ) :
    Cost A n {x | eval x p < 0} (n+1) (p.totalDegree + 2) := by
  simpa only [eval_neg, neg_pos, totalDegree_neg] using positive_cost (A := A) (-p)

end

end SharpLN.Formula
