module

public import PeriodHeight.Shift
public import PeriodHeight.Numerator

@[expose] public section

/-!
# Integer coefficients of the differentiated moment

Twice the divergence of a monomial Euler field is an integer
multiple of the monomial. The half-integer contribution from
a label rate becomes an integer at the same time.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Height

open scoped BigOperators

open SharpPeriods.Connection Finset MvPolynomial

variable {m d q n : ℕ}

def slope (a : Axis m q) (e : Fin m →₀ ℕ) : ℕ :=
  match a with
  | .inl j => 2*(e j+1)
  | .inr _ => 1

theorem slope_le (a : Axis m q) (e : States m d q) :
    slope a e.val ≤ 2*(cutoff m d q+1) := by
  cases a with
  | inl j => exact Nat.mul_le_mul_left 2 (Nat.succ_le_succ (power_le e j))
  | inr j => change 1 ≤ _; omega

def part (a : Axis m q) (p : Poly m) : Poly m :=
  match a with
  | .inl j => (-2 : ℝ) • (delta j p + p)
  | .inr _ => -p

theorem boundary_parts (v : Factors m q) :
    boundary ((-2 : ℝ) • v) = ∑ a, part a (v a) := by
  rw [boundary_scalar, boundary, smul_add, smul_smul, Fintype.sum_sum_type]
  rw [show (-2 : ℝ) * (1/2) = -1 by norm_num, neg_one_smul]
  simp only [part, Finset.smul_sum, Finset.sum_neg_distrib]

theorem part_coeff (a : Axis m q) (p : Poly m) (e : Fin m →₀ ℕ) :
    (part a p).coeff e = -(slope a e : ℝ) * p.coeff e := by
  cases a with
  | inr j => simp [part, slope]
  | inl j =>
    have he : (delta j p).coeff e = (e j : ℝ) * p.coeff e := by
      rw [as_sum p, map_sum, coeff_sum, coeff_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [delta_monomial, coeff_smul, smul_eq_mul]
      by_cases h : b = e
      · rw [h]
      · simp [coeff_monomial,h]
    have ha : (delta j p + p).coeff e = (delta j p).coeff e + p.coeff e := by simp
    simp only [part, slope, coeff_smul, ha, smul_eq_mul, he, Nat.cast_mul, Nat.cast_add,
      Nat.cast_one, Nat.cast_ofNat]
    ring

theorem part_degree (a : Axis m q) (p : Poly m) : (part a p).totalDegree ≤ p.totalDegree := by
  cases a with
  | inr j => simp [part]
  | inl j => exact (totalDegree_smul_le ..).trans ((totalDegree_add ..).trans (max_le (delta_degree ..) le_rfl))

variable (f : Slot m d q → Fin n) (x : Flat.Point n) (t : Power m d) (i : Key m d q)

theorem move_degree : (boundary (move f x t i)).totalDegree ≤ cutoff m d q := by
  rw [move, boundary_parts]
  refine totalDegree_finsetSum_le fun a _ => (part_degree ..).trans ?_
  have he := cutoff_eq (d := d) (show 0 < m+q by have := i.1.isLt; omega)
  rw [Pi.smul_apply, smul_eq_mul, he, add_comm]
  exact (totalDegree_mul ..).trans (Nat.add_le_add (mon_small t) (build_degree ..))

def row (e : States m d q) : Poly n :=
  ∑ a : Column m d q, if t.val+a.2.val = e.val then
    -C (slope a.1 e.val : ℝ) * right (table f) a i else 0

theorem row_eval (e : States m d q) : eval x (row f t i e) = (boundary (move f x t i)).coeff e.val := by
  rw [move, boundary_parts, coeff_sum, row, map_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [part_coeff]
  simp only [Pi.smul_apply, smul_eq_mul, liftNum, build, mon, Finset.mul_sum, mul_smul_comm, coeff_sum,
    monomial_mul_monomial, one_mul, coeff_smul, coeff_monomial]
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases h : t.val+z.val = e.val <;> simp [h]

def rowSize (m d q : ℕ) := columnCount m d q * (2*(cutoff m d q+1)*liftSize m d q)

theorem row_good (e : States m d q) : Good (row f t i e) (deg m d q) (rowSize m d q) := by
  refine Good.sum univ fun a _ => Good.indicator _ ?_
  have h := ((Good.num (n := n) (slope a.1 e.val)).neg.mono le_rfl (slope_le a.1 e)).mul (lifts_good f a i)
  simpa only [zero_add] using h

end SharpPeriods.Height
