module

public import PeriodFlat.Mask

@[expose] public section

/-!
# Eliminating one dependent state

Suppose a polynomial row annihilates the vector of states.
Away from one nonzero entry in that row, a polynomial matrix
recovers the states up to this scalar. Its pivot column is zero.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Flat

open scoped BigOperators

open SharpPeriods.Connection Finset MvPolynomial

variable {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]


variable (C : Mat n ι) (a b : ι)

def restore : Mat n ι := Matrix.of fun i j =>
  (if i = j then C a b else 0) - (if i = b then C a j else 0)

omit [Fintype ι] in
theorem restore_zero (i : ι) : restore C a b i b = 0 := sub_self _

omit [Fintype ι] in
theorem Small.restore {k : ℕ} (hc : Small C k) : Small (Flat.restore C a b) k := by
  intro i j
  have h (p : Prop) [Decidable p] (l : ι) :
      (if p then C a l else 0).totalDegree ≤ k := by
    split
    · exact hc _ _
    · simp
  change ((if i = j then C a b else 0) - (if i = b then C a j else 0)).totalDegree ≤ k
  rw [sub_eq_add_neg]
  exact (totalDegree_add _ _).trans (max_le (h _ b) (by simpa using h (i=b) j))

theorem restore_product (M : Mat n ι) (i j : ι) :
    (M * restore C a b) i j = M i j * C a b - M i b * C a j := by
  simp [Matrix.mul_apply, restore, mul_sub, mul_ite, sum_sub_distrib]

theorem restore_supported {s : Finset ι} (hu : supported s C) {M : Mat n ι}
    (hm : supported s M) : supported (s.erase b) (M * restore C a b) := by
  intro i j hj
  rw [restore_product]
  by_cases h : j = b
  · subst j; exact sub_self _
  have he : j ∉ s := fun ht => hj (mem_erase.mpr ⟨h, ht⟩)
  simp [hu a j he, hm i j he]

theorem restore_apply (x : Point n) (v : ι → ℝ)
    (h : (evalM x C).mulVec v = 0) :
    (evalM x (restore C a b)).mulVec v = eval x (C a b) • v := by
  have hh : ∑ j, eval x (C a j) * v j = 0 := congrFun h a
  funext i
  simp only [Matrix.mulVec, dotProduct, evalM_apply, restore, Matrix.of_apply, map_sub,
    apply_ite, map_zero, sub_mul, ite_mul, zero_mul]
  by_cases he : i = b <;> simp [he, hh]

theorem restore_mask (s : Finset ι) (x : Point n) (u : ι → ℝ)
    (h : (evalM x C).mulVec (mask s u) = 0) :
    (evalM x (restore C a b)).mulVec (mask (s.erase b) u) = eval x (C a b) • mask s u := by
  rw [← restore_apply C a b x _ h]
  funext i
  apply sum_congr rfl
  intro j _
  by_cases hj : j = b
  · simp [evalM_apply, hj, restore_zero]
  · simp [mask, mem_erase, hj]

end SharpPeriods.Flat
