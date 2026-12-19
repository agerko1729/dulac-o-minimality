module

public import PeriodRoots.Divided
public import Mathlib.Algebra.MvPolynomial.Equiv

@[expose] public section

/-!
# Polynomials of one variable and their degree
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Roots

open scoped BigOperators

open SharpLN.LN SharpPeriods.Exponential Finset MvPolynomial SharpPeriods.Horizontal

abbrev line := MvPolynomial.uniqueAlgEquiv ℂ (Fin 1)

theorem line_coeff (p : CP 1) (n : ℕ) :
    (line p).coeff n = p.coeff (Finsupp.single 0 n) := coeff_uniqueAlgEquiv ..

theorem line_eval (p : CP 1) (a : ℂ) :
    (line p).eval a = eval (fun _ => a) p := eval₂_const_uniqueAlgEquiv

theorem line_C (a : ℂ) : line (C a) = Polynomial.C a := line.commutes a

theorem line_root (a : ℂ) : line (root a) = Polynomial.X - Polynomial.C a := by
  apply Polynomial.funext
  intro x
  simp [root]

theorem line_degree (p : CP 1) : (line p).natDegree ≤ p.totalDegree := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [line_coeff]
  by_contra hn
  have hh := le_totalDegree (mem_support_iff.mpr hn)
  change (Finsupp.single (0 : Fin 1) i).degree ≤ _ at hh
  rw [Finsupp.degree_single] at hh
  exact hi.not_ge hh

theorem up_degree (p : RP 1) : (up 1 p).totalDegree ≤ p.totalDegree := by
  apply Finset.sup_le
  intro e he
  apply le_totalDegree
  simpa [mem_support_iff,up,coeff_map] using he

variable {r d q : ℕ}

theorem factors_degree (z : Space r) (s : Finset (Fin r)) : (factors z s).totalDegree ≤ s.card := by
  refine (totalDegree_finsetProd _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ s, 1 := Finset.sum_le_sum fun i _ =>
      (totalDegree_sub ..).trans (by simp)
    _ = _ := by simp

theorem basis_degree (z : Space r) (i : Fin r) : (basis z i).totalDegree ≤ r-1 := by
  simpa [basis] using factors_degree z (univ.erase i)

def power (d : ℕ) : Connection.Power 1 d := ⟨Finsupp.single 0 d,by simp⟩

def lead (s : Connection.Coeffs 1 d q) (a : Fin q) := s a (power d)

theorem line_lead (s : Connection.Coeffs 1 d q) (a : Fin q) :
    (line (up 1 (Connection.poly s a))).coeff d = lead s a := by
  simp only [line_coeff,up,coeff_map]
  exact congrArg Complex.ofRealHom (Connection.coeff_poly s a (power d))

theorem line_size (s : Connection.Coeffs 1 d q) (a : Fin q) (h : lead s a ≠ 0) :
    (line (up 1 (Connection.poly s a))).natDegree = d := by
  refine le_antisymm ((line_degree _).trans ((up_degree _).trans (Connection.poly_degree s a))) ?_
  exact Polynomial.le_natDegree_of_ne_zero (by rw [line_lead]; exact_mod_cast h)

end SharpPeriods.Roots
