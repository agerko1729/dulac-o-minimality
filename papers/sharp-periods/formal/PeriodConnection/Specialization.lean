module

public import PeriodConnection.Span
public import PeriodConnection.Generic
public import PeriodConnection.Euler

@[expose] public section

/-!
# A specialization giving full row rank

The columns are the Euler derivatives and the labeled
polynomial multiples of the unit vectors. At a diagonal
specialization these span the required row and weighted
column vectors. The constant column is recovered by summation.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Connection

open scoped BigOperators

open Finset MvPolynomial


variable {m d q : ℕ}

abbrev Axis (m q : ℕ) := Fin m ⊕ Fin q

def columns (P : Rows m q) : Axis m q → Rows m q
  | .inl a => fun i => delta a (P i)
  | .inr j => P j • basis m j

def diagonal (A : Labels m q) (d : ℕ) : Rows m q :=
  fun i => ∑ j, A i j • block d j

theorem diagonal_degree (A : Labels m q) (d : ℕ) (i : Fin q) :
    (diagonal A d i).totalDegree ≤ d :=
  totalDegree_finsetSum_le fun j _ => (totalDegree_smul_le _ _).trans (block_degree d j)

theorem delta_block (i : Fin m) (j : Option (Fin m)) :
    delta i (block d j) = if j = some i then (d : ℝ) • block d j else 0 := by
  cases j with
  | none => simp [block, delta]
  | some j =>
    simp only [block, X_pow_eq_monomial, delta_monomial]
    by_cases h : j = i <;> simp [h]

theorem delta_diagonal (A : Labels m q) (a : Fin m) (i : Fin q) :
    delta a (diagonal A d i) = (d : ℝ) • (A i (some a) • block d (some a)) := by
  simp only [diagonal, map_sum, map_smul, delta_block, smul_ite, smul_zero,
    Finset.sum_ite_eq', mem_univ, ite_true]
  exact smul_comm _ _ _

private def part (A : Labels m q) (d : ℕ) (j : Option (Fin m)) :=
  block d j • ∑ i, A i j • basis m i

private theorem part_apply (A : Labels m q) (j : Option (Fin m)) (i : Fin q) :
    part A d j i = A i j • block d j := by
  rw [part, Finset.smul_sum]
  have he (k : Fin q) : block d j • A k j • basis m k =
      (A k j • block d j) • basis m k := by rw [smul_assoc, smul_comm]
  simp only [he]
  exact congrFun (expand (fun k => A k j • block d j)).symm i

theorem diagonal_image {A : Labels m q} (h : GeneralPosition A) (hd : 0 < d) :
    Diagonal (columns (diagonal A d)) A d := by
  let P := diagonal A d
  let S := image (columns P) 0
  have row (i : Fin q) : P i • basis m i ∈ S := image_column (columns P) (.inr i)
  have col (a : Fin m) : part A d (some a) ∈ S := by
    have he : columns P (.inl a) = (d : ℝ) • part A d (some a) := by
      funext i
      simp only [P, columns, delta_diagonal, Pi.smul_apply, part_apply]
    have hn : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd)
    have hh := S.smul_mem (d : ℝ)⁻¹ (image_column (columns P) (.inl a))
    simpa only [he, smul_smul, inv_mul_cancel₀ hn, one_smul] using hh
  refine ⟨h, row, ?_⟩
  rintro (_ | a)
  · have he : ∑ j, part A d j = P := by
      funext i
      simp only [Finset.sum_apply, part_apply, P, diagonal]
    change part A d none ∈ S
    rw [Fintype.sum_option] at he
    have hv : P ∈ S := by
      rw [expand P]
      exact S.sum_mem fun i _ => row i
    rw [eq_sub_of_add_eq he]
    exact S.sub_mem hv (S.sum_mem fun i _ => col i)
  · exact col a

def cutoff (m d q : ℕ) := (m+q)*d

def excess (m d q : ℕ) := (m+q-1)*d

theorem cutoff_eq (h : 0 < m+q) : cutoff m d q = excess m d q + d := by
  unfold cutoff excess
  exact ((congrArg (· * d) (show m+q-1+1 = m+q by omega)).symm.trans (Nat.succ_mul _ _))

def Reaches (P : Rows m q) (n e : ℕ) : Prop :=
  ∀ x : Rows m q, (∀ i, (x i).totalDegree ≤ n) → x ∈ image (columns P) e

theorem exists_reaches (m d q : ℕ) (hd : 0 < d) :
    ∃ s : Coeffs m d q, Reaches (poly s) (cutoff m d q) (excess m d q) := by
  obtain ⟨A, h⟩ := exists_general_position (ι := Fin q) (κ := Option (Fin m))
  refine ⟨coefficients d (diagonal A d), ?_⟩
  rw [funext (poly_rep (diagonal A d) (diagonal_degree A d))]
  exact (diagonal_image h hd).surjective

end SharpPeriods.Connection
