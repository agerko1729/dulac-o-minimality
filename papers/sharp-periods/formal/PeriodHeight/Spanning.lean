module

public import PeriodHeight.Columns
public import PeriodHeight.Gram

@[expose] public section

/-!
# Full row rank at one specialization

Convert bounded polynomial fields to vectors of coefficients.
The matrix acts by exactly the original polynomial balance law.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Height

open scoped BigOperators

open SharpPeriods.Connection Finset MvPolynomial Matrix

variable {m d q n : ℕ} (f : Slot m d q → Fin n) (x : Flat.Point n)

def build (v : Column m d q → ℝ) : Factors m q :=
  fun a => ∑ e, v (a,e) • mon e

theorem build_degree (v : Column m d q → ℝ) (a : Axis m q) :
    (build v a).totalDegree ≤ excess m d q :=
  totalDegree_finsetSum_le fun e _ => (totalDegree_smul_le ..).trans (mon_small e)

theorem build_inverse {v : Factors m q} (h : ∀ a, (v a).totalDegree ≤ excess m d q) :
    build (fun a : Column m d q => (v a.1).coeff a.2.val) = v :=
  funext fun a => (expand_poly _ (h a)).symm

theorem act (v : Column m d q → ℝ) :
    (table f).map (eval x) *ᵥ v =
      extract (cutoff m d q) (balance (poly (read f x)) (build v)) := by
  funext i
  simp only [mulVec, dotProduct, Matrix.map_apply, table_eval, extract, flatten, coefficients,
    balance, combine_coord, build, Finset.sum_mul, smul_mul_assoc, coeff_sum, coeff_smul, smul_eq_mul]
  rw [Fintype.sum_prod_type]
  simp only [mul_comm]

theorem balanced_degree (v : Column m d q → ℝ) (i : Fin q) :
    (balance (poly (read f x)) (build v) i).totalDegree ≤ cutoff m d q := by
  rw [balance, combine_coord, cutoff_eq (by have := i.isLt; omega)]
  exact totalDegree_finsetSum_le fun a _ =>
    (totalDegree_mul ..).trans (Nat.add_le_add (build_degree v a) ((columns_shape f a i).degree x))

theorem spanning (h : Reaches (poly (read f x)) (cutoff m d q) (excess m d q)) :
    Function.Surjective ((table f).map (eval x)).mulVec := by
  intro w
  let P := poly (read id w)
  obtain ⟨v, hv, he⟩ := h P (poly_degree _)
  refine ⟨fun a => (v a.1).coeff a.2.val, ?_⟩
  rw [act, build_inverse hv, balance, he]
  funext i
  exact coeff_poly _ _ _

def minorPoly := divider (table f)

theorem nonzero (e : Slot m d q ≃ Fin n) (hd : 0 < d) : minorPoly e ≠ 0 := by
  obtain ⟨s, hs⟩ := exists_reaches m d q hd
  let y := flatten s ∘ e.symm
  have hy : read e y = s := by funext i j; simp [Connection.read, y, flatten]
  have hn := divider_ne (spanning e y (by rwa [hy]))
  intro h
  exact hn (by rw [← minorPoly, h, map_zero])

end SharpPeriods.Height
