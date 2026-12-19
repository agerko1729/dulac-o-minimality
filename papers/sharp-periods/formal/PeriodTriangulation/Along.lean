module

public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Tactic

@[expose] public section

/-!
# Leading coefficient along parallel lines

The coefficient of the power corresponding to the
total degree is independent of the base point. A
direction where it is nonzero works on every translate.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Triangulating

open Set

namespace Directions

open Polynomial

variable {m : ℕ} (x v : Fin m → ℝ) (p : MvPolynomial (Fin m) ℝ)

def top := MvPolynomial.homogeneousComponent p.totalDegree p

theorem top_le : (top p).totalDegree ≤ p.totalDegree := by
  apply MvPolynomial.totalDegree_le_of_support_subset
  rw [top,MvPolynomial.support_homogeneousComponent]
  exact Finset.filter_subset _ _

theorem top_ne (h : p ≠ 0) : top p ≠ 0 := by
  obtain ⟨s,hs,he⟩ := p.support.exists_mem_eq_sup (by simpa using h) (fun s => s.degree)
  change p.totalDegree = s.degree at he
  intro hz
  have h' : s ∈ (top p).support := by
    rw [top,MvPolynomial.support_homogeneousComponent,Finset.mem_filter]
    exact ⟨hs,he.symm⟩
  simp [hz] at h'

def affine (i : Fin m) : Polynomial ℝ := C (x i) + C (v i)*X

theorem affine_le (i : Fin m) : (affine x v i).natDegree ≤ 1 :=
  (natDegree_add_le ..).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans natDegree_X_le))

theorem affine_one (i : Fin m) : (affine x v i).coeff 1 = v i := by simp [affine]

theorem parts (d : Fin m →₀ ℕ) (s : Finset (Fin m)) :
    (∏ i ∈ s, affine x v i ^ d i).natDegree ≤ ∑ i ∈ s, d i ∧
    (∏ i ∈ s, affine x v i ^ d i).coeff (∑ i ∈ s, d i) = ∏ i ∈ s, v i ^ d i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hd : (affine x v i ^ d i).natDegree ≤ d i := by
      simpa only [mul_one] using natDegree_pow_le_of_le (d i) (affine_le x v i)
    have hc : (affine x v i ^ d i).coeff (d i) = v i ^ d i := by
      simpa only [mul_one,affine_one] using coeff_pow_of_natDegree_le (m := d i) (affine_le x v i)
    simp only [Finset.prod_insert hi,Finset.sum_insert hi]
    exact ⟨natDegree_mul_le.trans (Nat.add_le_add hd ih.1),by
      rw [coeff_mul_add_eq_of_natDegree_le hd ih.1,hc,ih.2]⟩

def term (d : Fin m →₀ ℕ) : Polynomial ℝ := C (p.coeff d) * ∏ i, affine x v i ^ d i

theorem term_le (d : Fin m →₀ ℕ) : (term x v p d).natDegree ≤ d.degree := by
  rw [Finsupp.degree_eq_sum]
  exact (natDegree_C_mul_le _ _).trans (parts x v d Finset.univ).1

theorem term_coeff (d : Fin m →₀ ℕ) :
    (term x v p d).coeff d.degree = p.coeff d * ∏ i, v i ^ d i := by
  rw [term,coeff_C_mul,Finsupp.degree_eq_sum,(parts x v d Finset.univ).2]

def along := ∑ d ∈ p.support, term x v p d

theorem along_eval (z : ℝ) :
    (along x v p).eval z = MvPolynomial.eval (x + z • v) p := by
  simp only [along,term,affine,eval_finsetSum,eval_mul,eval_add,eval_pow,eval_prod,eval_C,eval_X,
    MvPolynomial.eval_eq',Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_comm z]

theorem along_le : (along x v p).natDegree ≤ p.totalDegree :=
  natDegree_sum_le_of_forall_le _ _ (fun d hd => (term_le x v p d).trans (MvPolynomial.le_totalDegree hd))

theorem along_coeff : (along x v p).coeff p.totalDegree = MvPolynomial.eval v (top p) := by
  rw [along,finsetSum_coeff,MvPolynomial.eval_eq',top,MvPolynomial.support_homogeneousComponent,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro d hd
  by_cases h : d.degree = p.totalDegree
  · rw [ite_eq_left h,MvPolynomial.coeff_homogeneousComponent,ite_eq_left h,← h,term_coeff]
  · rw [ite_eq_right h]
    exact coeff_eq_zero_of_natDegree_lt ((term_le x v p d).trans_lt (lt_of_le_of_ne (MvPolynomial.le_totalDegree hd) h))

theorem along_deriv (h : MvPolynomial.eval v (top p) ≠ 0) (z : ℝ) :
    (derivative^[p.totalDegree] (along x v p)).eval z ≠ 0 := by
  have hz : (derivative^[p.totalDegree] (along x v p)).natDegree = 0 := by
    have h₁ := natDegree_iterate_derivative (along x v p) p.totalDegree
    have h₂ := along_le x v p
    omega
  rw [eq_C_of_natDegree_eq_zero hz,eval_C,coeff_iterate_derivative,zero_add,along_coeff,
    Nat.descFactorial_self,nsmul_eq_mul]
  exact mul_ne_zero (by exact_mod_cast Nat.factorial_ne_zero _) h

end Directions


end SharpPeriods.Triangulating
