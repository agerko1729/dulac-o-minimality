module

public import PeriodFlat.Data

@[expose] public section

/-!
# Coordinate projections and zero columns

Work in a fixed state space and set deleted coordinates to
zero. This keeps the same indexing sets while decreasing the
number of active coordinates.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Flat

open scoped BigOperators

open SharpPeriods.Connection Finset MvPolynomial Set

variable {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]


def mask (s : Finset ι) (u : ι → ℝ) (i : ι) := if i ∈ s then u i else 0

def cut (s : Finset ι) (v : Point n → ι → ℝ) (x : Point n) := mask s (v x)

def trim (s : Finset ι) (A : Mat n ι) : Mat n ι :=
  Matrix.of fun i j => if i ∈ s then A i j else 0

def supported (s : Finset ι) (A : Mat n ι) := ∀ i j, j ∉ s → A i j = 0

omit [Fintype ι] in
theorem cut_cut {s t : Finset ι} (h : t ⊆ s) (v : Point n → ι → ℝ) :
    cut t (cut s v) = cut t v := by
  funext x i
  by_cases hi : i ∈ t
  · simp only [cut, mask, hi, h hi, ite_true]
  · simp only [cut, mask, hi, ite_false]

theorem cut_univ (v : Point n → ι → ℝ) : cut univ v = v := by
  funext x i
  simp [cut, mask]

omit [Fintype ι] in
theorem mask_scale (s : Finset ι) (a : ℝ) (v : ι → ℝ) : mask s (a • v) = a • mask s v := by
  funext i
  by_cases h : i ∈ s <;> simp [mask,h]

omit [Fintype ι] in
theorem dv_cut (s : Finset ι) (v : Point n → ι → ℝ) (j : Fin n) (x : Point n) :
    dv j (cut s v) x = mask s (dv j v x) := by
  funext i
  by_cases hi : i ∈ s <;> simp [cut, mask, dv, Transport.dir, hi]

theorem trim_apply (s : Finset ι) (A : Mat n ι) (x : Point n) (u : ι → ℝ) :
    (evalM x (trim s A)).mulVec u = mask s ((evalM x A).mulVec u) := by
  funext i
  by_cases hi : i ∈ s <;> simp [mask, trim, Matrix.mulVec, dotProduct, evalM_apply, hi]

omit [Fintype ι] in
theorem Small.trim {A : Mat n ι} {a : ℕ} (h : Small A a) (s : Finset ι) : Small (trim s A) a := by
  intro i j
  by_cases hi : i ∈ s
  · simpa [Flat.trim, hi] using h i j
  · simp [Flat.trim,hi]

namespace supported

variable {A B : Mat n ι} {s : Finset ι} {D : Data n ι}

omit [DecidableEq ι] in
theorem mul (h : supported s B) (A : Mat n ι) : supported s (A*B) :=
  fun i j hj => by simp only [Matrix.mul_apply, h _ j hj, mul_zero, sum_const_zero]

omit [Fintype ι] in
theorem trim (h : supported s B) (t : Finset ι) : supported s (trim t B) :=
  fun i j hj => by simp [Flat.trim, h i j hj]

omit [DecidableEq ι] in
theorem cov (h : ∀ i, supported s (D.num i)) (hb : supported s B) (j : Fin n) :
    supported s (D.cov j B) := by
  intro a b hh
  have hg := (h j).mul B a b hh
  simp [Data.cov, pd, hb a b hh, hg]

omit [DecidableEq ι] in
theorem curl (h : ∀ i, supported s (D.num i)) (i j : Fin n) : supported s (D.curl i j) :=
  fun a b hb => by simp [Data.curl, cov h (h j) i a b hb, cov h (h i) j a b hb]

omit [DecidableEq ι] in
theorem gap (h : ∀ i, supported s (D.num i)) (hb : supported s B) (D₀ : Data n ι) (i : Fin n) :
    supported s (D.gap D₀ B i) :=
  fun a b he => by simp [Data.gap, cov h hb i a b he, hb.mul (D₀.num i) a b he]

end supported

end SharpPeriods.Flat
