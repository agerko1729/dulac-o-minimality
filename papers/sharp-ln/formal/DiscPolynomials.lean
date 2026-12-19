module

public import FixedRestriction
public import SharpLN.LogNoetherian

/-! # Normalized derivative polynomials on the doubled disc -/

@[expose] public section
noncomputable section
namespace Pfaffian.Fixed
open SharpLN.Polynomial
open MvPolynomial (X)

abbrev Poly := MvPolynomial (Fin 4) ℂ

/-- The state order is the reciprocal, sine, cosine and the rule. -/
def term (b : ℝ) (d : ℕ) (i : Fin 4) (j k : ℕ) : Poly :=
  MvPolynomial.C (b : ℂ) * X 0 ^ d * X i ^ j * X 3 ^ k

def rhs (t c : ℝ) : Fin 4 → Poly :=
  ![term (1/8) 2 0 0 0,
    term (t/8) 2 2 1 0,
    term (-t/8) 2 1 1 0,
    term (-c/4) 3 2 1 2 + term (c*t/8) 4 1 1 2]

private theorem degree_mul (p : Poly) (i : Fin 4) (d : ℕ) :
    (p * X i ^ d).totalDegree ≤ p.totalDegree + d := by
  simpa only [MvPolynomial.totalDegree_X_pow] using MvPolynomial.totalDegree_mul p (X i ^ d)

private theorem norm_mul_X (p : Poly) (i : Fin 4) (d : ℕ) :
    norm₁ (p * X i ^ d) ≤ norm₁ p := by
  refine (norm₁_mul_le _ _).trans ?_
  have h := norm₁_pow_le (X i : Poly) d
  rw [norm₁_X,one_pow] at h
  exact mul_le_of_le_one_right (norm₁_nonneg _) h

theorem term_degree (b d i j k) : (term b d i j k).totalDegree ≤ d+j+k := by
  unfold term
  refine (degree_mul _ _ _).trans (Nat.add_le_add_right ?_ k)
  refine (degree_mul _ _ _).trans (Nat.add_le_add_right ?_ j)
  simpa only [MvPolynomial.totalDegree_C,zero_add] using degree_mul (MvPolynomial.C (b : ℂ)) 0 d

theorem term_norm (b d i j k) : norm₁ (term b d i j k) ≤ |b| := by
  unfold term
  refine (norm_mul_X _ _ _).trans ((norm_mul_X _ _ _).trans ((norm_mul_X _ _ _).trans ?_))
  simp only [norm₁_C,Complex.norm_real,Real.norm_eq_abs,le_refl]

theorem rhs_degree (t c : ℝ) (i : Fin 4) : (rhs t c i).totalDegree ≤ 7 := by
  fin_cases i
  · exact (term_degree _ _ _ _ _).trans (by decide)
  · exact (term_degree _ _ _ _ _).trans (by decide)
  · exact (term_degree _ _ _ _ _).trans (by decide)
  exact (MvPolynomial.totalDegree_add _ _).trans
    (max_le ((term_degree _ _ _ _ _).trans (by decide)) (term_degree _ _ _ _ _))

theorem rhs_norm {t c : ℝ} (ht : 0 < t) (ht' : t ≤ 8) (hc : 0 < c) (hc' : c ≤ 1/8)
    (i : Fin 4) : norm₁ (rhs t c i) ≤ 2 := by
  fin_cases i
  · exact (term_norm _ _ _ _ _).trans (by norm_num)
  · exact (term_norm _ _ _ _ _).trans (by rw [abs_le]; constructor <;> linarith)
  · exact (term_norm _ _ _ _ _).trans (by rw [abs_le]; constructor <;> linarith)
  refine (norm₁_add_le _ _).trans ((add_le_add (term_norm _ _ _ _ _) (term_norm _ _ _ _ _)).trans ?_)
  rw [abs_of_nonpos (by linarith),abs_of_nonneg (by positivity)]
  nlinarith

end Pfaffian.Fixed
