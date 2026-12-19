module

public import PeriodElimination.Transfer
public import SharpLN.ProjectionTests

@[expose] public section

/-!
# Coefficient growth under differentiation, multiplication and lifting
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Elimination

open scoped BigOperators

open SharpLN.Delineation SharpPeriods.Height Finset Polynomial

variable {n d a b : ℕ}

def Tall (p : Family (Fin n)) (a : ℕ) : Prop := ∀ j, Bound (p.coeff j) a

namespace Tall

variable {p q : Family (Fin n)}

theorem mono (h : Tall p a) (he : a ≤ b) : Tall p b := fun j => (h j).mono he

theorem axis : Tall (X : Family (Fin n)) 1 := by
  intro j
  rw [coeff_X]
  split <;> first | exact Bound.one | exact Bound.zero _

theorem der (h : Tall p a) (hd : p.natDegree ≤ d) : Tall p.derivative (a*(d+1)) := by
  intro j
  rw [coeff_derivative]
  by_cases he : j ≤ d
  · have hb : (j : Base (Fin n))+1 = MvPolynomial.C (↑(j+1) : ℝ) := by simp
    rw [hb]
    exact (h _).mul ((Bound.num _).mono (by omega))
  rw [coeff_eq_zero_of_natDegree_lt (show p.natDegree < j+1 by omega),zero_mul]
  exact Bound.zero _

theorem iterate (h : Tall p a) (hd : SharpLN.Delineation.Bounded p d) (j : ℕ) :
    Tall (derivative^[j] p) (a*(d+1)^j) := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    rw [Function.iterate_succ_apply',pow_succ,← mul_assoc]
    exact ih.der (hd.iterate j).vertical

theorem mul (h : Tall p a) (g : Tall q b) (hd : (p*q).natDegree ≤ d) :
    Tall (p*q) ((d+1)*(a*b)) := by
  intro j
  by_cases hj : j ≤ d
  · rw [coeff_mul]
    refine (Bound.sum _ (fun i _ => (h i.1).mul (g i.2))).mono ?_
    simpa using Nat.mul_le_mul_right (a*b) (show j+1 ≤ d+1 by omega)
  rw [coeff_eq_zero_of_natDegree_lt (show (p*q).natDegree < j by omega)]
  exact Bound.zero _

theorem flat (h : Tall p a) (hd : p.natDegree ≤ d) :
    Bound (flatten p) ((d+1)*a) := by
  unfold flatten
  have ht (j) := (rename_bound Fin.castSucc (h j)).mul (pow_bound (Bound.coord (Fin.last n)) j)
  simp only [one_pow,mul_one] at ht
  refine (Bound.sum _ (fun j _ => ht j)).mono ?_
  simpa using Nat.mul_le_mul_right a (Nat.succ_le_succ hd)

end Tall

def liftSize (d a : ℕ) := (a+1)*(d+2)^(d+3)

theorem lift_tall {s : Finset (Base (Fin (n+1)))}
    (hd : ∀ p ∈ s, p.totalDegree ≤ d) (hb : ∀ p ∈ s, Bound p a)
    {p : Family (Fin n)} (hp : p ∈ lifting s d) : Tall p (liftSize d a) := by
  obtain ⟨q,hq,j,hj,rfl⟩ := lifting_mem.mp hp
  have hg := lifting_degree hd (initial_subset s d hq)
  have hh : Tall q (a+1) := by
    rcases mem_insert.mp hq with rfl | hq
    · exact Tall.axis.mono (by omega)
    obtain ⟨p0,h0,rfl⟩ := mem_image.mp hq
    exact fun i => (slice_bound (hb p0 h0) i).mono (by omega)
  exact (hh.iterate hg j).mono (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hj.le))

end SharpPeriods.Elimination
