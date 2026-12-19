module

public import PeriodConnection.Pivot

@[expose] public section

/-!
# Vertical vectors and integration by parts

Use Euler-coordinate fields bⱼ = Xⱼ vⱼ. The other components
of v encode the negatives of the logarithmic multipliers.
Their signed contribution to divergence therefore has a plus
sign for inverse square-root moments.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Connection

open scoped BigOperators

open Finset MvPolynomial


variable {m q : ℕ}

def field (v : Factors m q) (k : Fin m) := X k * v (.inl k)

def rate (v : Factors m q) (j : Fin q) := -v (.inr j)

def action (v : Factors m q) (p : Poly m) : Poly m := ∑ k, v (.inl k) * delta k p

def balance (P : Rows m q) (v : Factors m q) := combine (columns P) v

theorem action_eq (v : Factors m q) (p : Poly m) :
    action v p = ∑ k, field v k * pderiv k p := by
  refine sum_congr rfl fun k _ => ?_
  change v (.inl k) * (X k * pderiv k p) = (X k * v (.inl k)) * pderiv k p
  rw [← mul_assoc, mul_comm (v _)]

theorem balance_eq (P : Rows m q) (v : Factors m q) (i : Fin q) :
    balance P v i = action v (P i) + v (.inr i) * P i := by
  rw [balance, combine_coord, Fintype.sum_sum_type]
  simp [action, columns, basis, Pi.single_apply, mul_ite]

theorem balance_sub (P : Rows m q) (u v : Factors m q) :
    balance P (u-v) = balance P u - balance P v := by
  simp [balance, combine, sub_smul, sum_sub_distrib]

def boundary (v : Factors m q) : Poly m :=
  (∑ k, (delta k (v (.inl k)) + v (.inl k))) + (1/2 : ℝ) • ∑ i, v (.inr i)

theorem boundary_eq (v : Factors m q) :
    boundary v = (∑ k, pderiv k (field v k)) - C (1/2) * ∑ i, rate v i := by
  have ht (k : Fin m) : pderiv k (field v k) = delta k (v (.inl k)) + v (.inl k) := by
    simp [field, delta, mul_comm, add_comm]
  simp [ht, boundary, rate, smul_eq_C_mul]

theorem boundary_sub (u v : Factors m q) : boundary (u-v) = boundary u - boundary v := by
  simp only [boundary, Pi.sub_apply, map_sub, sum_add_distrib, sum_sub_distrib, smul_sub]
  abel

def evolve (v : Factors m q) (p : Poly m) := action v p + p * boundary v

variable {σ : Type} {v : Input σ → Factors m q} {u : Input σ → Poly m} {n d a b : ℕ}

theorem boundary_shape (h : ∀ i, Shape (fun z => v z i) d a) :
    Shape (fun z => boundary (v z)) d a := by
  apply Shape.add
  · exact Shape.sum univ fun k _ => ((h (.inl k)).euler k).add (h (.inl k))
  · exact (Shape.sum univ (fun i _ => h (.inr i))).left _

theorem evolve_shape (hv : ∀ i, Shape (fun z => v z i) d a) (hu : Shape u n b) :
    Shape (fun z => evolve (v z) (u z)) (d+n) (a+b) := by
  apply Shape.add
  · exact Shape.sum univ fun j _ => (hv (.inl j)).mul (hu.euler j)
  · simpa only [add_comm n, add_comm b] using hu.mul (boundary_shape hv)

theorem field_shape (hv : ∀ i, Shape (fun z => v z i) d a) (k : Fin m) :
    Shape (fun z => field (v z) k) (1+d) a := by
  simpa only [field, zero_add] using
    (Shape.constant (a := 0) (d := 1) (X k : Poly m) (by simp)).mul (hv (.inl k))

end SharpPeriods.Connection
