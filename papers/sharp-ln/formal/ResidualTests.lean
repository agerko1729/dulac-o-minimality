module

public import ScalarCrossings
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Analysis.Analytic.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-! # Testing the residual on a polynomial graph by two polynomial equations -/

@[expose] public section
noncomputable section
open Set MvPolynomial SharpLN.LN SharpLN.Filtration SharpLN.Unary
namespace Pfaffian.Crossings

def ruleGraph (B : Set (ℝ × ℝ)) (q : ℝ × ℝ → ℝ) : Set (RealSpace 3) :=
  {z | (z 0,z 1) ∈ B ∧ q (z 0,z 1) = z 2}

local notation "Poly" => MvPolynomial (Fin 4) ℝ

def testPoly (p : Polynomial ℝ) (i : Fin 4) : Poly := X i - p.toMvPolynomial 0

def signPoly (p : Polynomial ℝ) (e : ℝ) : Poly :=
  let r := testPoly p.derivative 2
  if e = 0 then r else C e * r * X 3^2 - 1

theorem test_degree (p : Polynomial ℝ) (i : Fin 4) :
    (testPoly p i).totalDegree ≤ p.natDegree + 1 := by
  refine (totalDegree_sub _ _).trans (max_le (by simp) ?_)
  conv_lhs => rw [p.as_sum_range_C_mul_X_pow, map_sum]
  refine totalDegree_finsetSum_le fun j hj => ?_
  rw [map_mul, map_pow, Polynomial.toMvPolynomial_C, Polynomial.toMvPolynomial_X]
  refine (totalDegree_mul _ _).trans ?_
  simpa [totalDegree_X_pow] using (Finset.mem_range.mp hj).le

theorem sign_degree (p : Polynomial ℝ) (e : ℝ) :
    (signPoly p e).totalDegree ≤ p.natDegree + 3 := by
  have h := test_degree p.derivative 2
  have k := Polynomial.natDegree_derivative_le p
  dsimp only [signPoly]
  split
  · omega
  refine (totalDegree_sub _ _).trans (max_le ?_ (by simp))
  refine (totalDegree_mul _ _).trans ?_
  have l := totalDegree_mul (C e) (testPoly p.derivative 2)
  rw [totalDegree_C,zero_add] at l
  rw [totalDegree_X_pow]
  omega

def pieces (B : Set (ℝ × ℝ)) (q : ℝ × ℝ → ℝ) (p : Polynomial ℝ) (e : ℝ) :
    Fin 3 → Set (RealSpace 4) :=
  ![Fin.init ⁻¹' ruleGraph B q,zeros (testPoly p 1),zeros (signPoly p e)]

private theorem witness (r : ℝ) : (∃ w : ℝ, r * w^2 = 1) ↔ 0 < r := by
  constructor
  · rintro ⟨w,hw⟩
    exact pos_of_mul_pos_left (by rw [hw]; norm_num) (sq_nonneg w)
  intro hr
  exact ⟨(Real.sqrt r)⁻¹,by rw [inv_pow,Real.sq_sqrt hr.le,mul_inv_cancel₀ hr.ne']⟩

private theorem test_eval (p : Polynomial ℝ) (i : Fin 4) (z : RealSpace 4) :
    eval z (testPoly p i) = z i - p.eval (z 0) := by
  simp [testPoly,eval_toMvPolynomial]

private theorem sign_eval (p : Polynomial ℝ) (e : ℝ) (z : RealSpace 4) :
    z ∈ zeros (signPoly p e) ↔
      if e = 0 then z 2 = p.derivative.eval (z 0)
      else e * (z 2 - p.derivative.eval (z 0)) * z 3^2 = 1 := by
  by_cases h : e = 0 <;> simp [zeros,signPoly,h,test_eval,sub_eq_zero]

theorem tests_eq (B : Set (ℝ × ℝ)) (q : ℝ × ℝ → ℝ) (p : Polynomial ℝ) (e : ℝ) :
    trace (Fin.init '' (Fin.init '' (Fin.init '' (⋂ i, pieces B q p e i)))) =
      residual B q p.eval p.derivative.eval e := by
  ext x
  rw [image_image,image_image]
  constructor
  · rintro ⟨z,hz,hx⟩
    have h₀ : (z 0,z 1) ∈ B ∧ q (z 0,z 1) = z 2 := mem_iInter.mp hz 0
    have h₁ : eval z (testPoly p 1) = 0 := mem_iInter.mp hz 1
    have h₂ := (sign_eval p e z).mp (mem_iInter.mp hz 2)
    have he : z 0 = x := congrFun hx 0
    rw [test_eval,sub_eq_zero,he] at h₁
    rw [he,h₁] at h₀
    rw [he,← h₀.2] at h₂
    refine ⟨h₀.1,?_⟩
    split at h₂ <;> rename_i he'
    · simpa [he'] using h₂
    rw [ite_eq_right he']
    exact (witness _).mp ⟨_,h₂⟩
  rintro ⟨h,h'⟩
  obtain ⟨w,hw⟩ : ∃ w : ℝ, if e = 0 then q (x,p.eval x) = p.derivative.eval x
      else e * (q (x,p.eval x) - p.derivative.eval x) * w^2 = 1 := by
    by_cases he : e = 0
    · exact ⟨0,by simpa [he] using h'⟩
    simp only [he,↓reduceIte] at h' ⊢
    exact (witness _).mpr h'
  let z : RealSpace 4 := ![x,p.eval x,q (x,p.eval x),w]
  refine ⟨z,mem_iInter.mpr fun i => ?_,?_⟩
  · fin_cases i
    · exact ⟨h,rfl⟩
    · change eval z (testPoly p 1) = 0
      simp [test_eval,z]
    exact (sign_eval p e z).mpr hw
  funext i
  fin_cases i
  rfl

theorem polynomial_intersections {I : Set ℝ} {B : Set (ℝ × ℝ)} {q : ℝ × ℝ → ℝ}
    {f : ℝ → ℝ} (p : Polynomial ℝ) {k : ℕ}
    (ho : IsOpen I) (hi : IsPreconnected I) (hf : AnalyticOnNhd ℝ f I)
    (hd : ∀ x ∈ I, HasDerivAt f (q (x,f x)) x) (hb : ∀ x ∈ I, (x,f x) ∈ B)
    (hq : ∀ x ∈ I, ContDiffAt ℝ 1 q (x,f x))
    (hs : ∀ e, IntervalPartition (residual B q p.eval p.derivative.eval e) k) :
    EqOn f p.eval I ∨ (hits I f p.eval).Finite ∧ (hits I f p.eval).ncard ≤ 9*k :=
  intersections ho hi hf (fun x _ => AnalyticOnNhd.eval_polynomial p x (mem_univ x))
    hd hb hq (fun x _ => p.hasDerivAt x) hs

end Pfaffian.Crossings
