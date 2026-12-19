module

public import PeriodFlat.Base

@[expose] public section

/-!
# Recovering the weighted volume after elimination

Number the polynomial output row in the coefficient ordering.
Multiplication by the recovery matrix and division by the
current denominator then returns the actual weighted integral.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Flat

open scoped BigOperators

open SharpPeriods.Connection Finset MvPolynomial Volumes Set


namespace Volume

variable {m d l : ℕ}

abbrev Values (m d l : ℕ) := J m d l → R m d l

def pairing (L : Values m d l) (x : Space m d l) (v : J m d l → ℝ) :=
  ∑ i, eval x (L i) * v i

theorem output (T : Pivot m d (l+2)) :
    ∃ L : Values m d l, (∀ i, (L i).totalDegree ≤ l+1) ∧
      ∀ x, decode x ∈ T.regular → decode x ∈ admissible m d l →
        approximation (decode x) = pairing L x (moments x) := by
  obtain ⟨p, h⟩ := T.represents
  let b : Slot m d (l+2) → R m d l := fun i => X (index m d l i)
  let L := fun i : J m d l => clearDen 1 b (l+1) (p ((number m d l).symm i))
  refine ⟨L, fun i => ?_, fun x hx ha => ?_⟩
  · have ht := clear_degree 1 b (d := 1) (by simp) (by simp [b]) (h.degree ((number m d l).symm i))
    simpa only [mul_one] using ht
  · have hb : ∀ i, eval x (b i) = eval x 1 * flatten (decode x) i := by
      intro i
      simp [b, flatten, decode]
    have he (i : J m d l) : eval x (L i) = eval (flatten (decode x)) (p ((number m d l).symm i)) := by
      rw [show L i = clearDen 1 b (l+1) _ from rfl, clear_eval 1 b hb (h.degree _)]
      simp
    rw [h.value _ hx ha]
    unfold pairing
    simp only [he, moments]
    exact ((number m d l).symm.sum_comp (fun i => eval (flatten (decode x)) (p i) * vector (decode x) i)).symm

def push (L : Values m d l) (B : Mat (arity m d l) (J m d l)) : Values m d l :=
  fun k => ∑ i, L i * B i k

theorem push_degree {L : Values m d l} {B : Mat (arity m d l) (J m d l)} {a b : ℕ}
    (hl : ∀ i, (L i).totalDegree ≤ a) (hb : Small B b) (i : J m d l) :
    (push L B i).totalDegree ≤ a+b :=
  totalDegree_finsetSum_le fun k _ => (totalDegree_mul _ _).trans (Nat.add_le_add (hl k) (hb k i))

theorem push_value (L : Values m d l) (B : Mat (arity m d l) (J m d l))
    (x : Space m d l) (v : J m d l → ℝ) :
    pairing (push L B) x v = pairing L x ((evalM x B).mulVec v) := by
  simp only [pairing, push, map_sum, map_mul, Matrix.mulVec, dotProduct, evalM_apply,
    Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [sum_comm]

theorem pairing_scale (L : Values m d l) (x : Space m d l) (r : ℝ) (v : J m d l → ℝ) :
    pairing L x (r • v) = r * pairing L x v := by
  simp only [pairing, Pi.smul_apply, smul_eq_mul, mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

end Volume

end SharpPeriods.Flat
