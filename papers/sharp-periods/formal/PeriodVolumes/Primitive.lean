module

public import PeriodVolumes.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Topology.Algebra.Polynomial

@[expose] public section

/-!
# Polynomial primitives with external parameters

Integration in the last variable increases the total degree by
at most one, including the parameter variables.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Volumes

open SharpLN.LN Set MeasureTheory Boxes MvPolynomial

namespace Line

variable {k : ℕ} (p : RPoly (k+1)) (t : RealSpace k)

def integrand (x : ℝ) := eval (Fin.snoc t x) p

def primitive : RPoly (k+1) :=
  ∑ e ∈ p.support, monomial e (p.coeff e / (e (Fin.last k)+1)) * X (Fin.last k)

theorem primitive_degree : (primitive p).totalDegree ≤ p.totalDegree+1 := by
  refine totalDegree_finsetSum_le fun e he => (totalDegree_mul ..).trans ?_
  exact Nat.add_le_add ((totalDegree_monomial_le ..).trans (le_totalDegree he)) (by simp)

private theorem mono_eval (e : Fin (k+1) →₀ ℕ) (a x : ℝ) :
    eval (Fin.snoc t x) (monomial e a) =
      (a * ∏ i, t i ^ e i.castSucc) * x ^ e (Fin.last k) := by
  rw [eval_monomial,e.prod_fintype _ (fun _ => pow_zero _),Fin.prod_univ_castSucc]
  simp only [Fin.snoc_castSucc,Fin.snoc_last,mul_assoc]

private theorem term_deriv (e : Fin (k+1) →₀ ℕ) (a x : ℝ) :
    HasDerivAt (fun y => eval (Fin.snoc t y)
      (monomial e (a / (e (Fin.last k)+1)) * X (Fin.last k)))
      (eval (Fin.snoc t x) (monomial e a)) x := by
  simp only [eval_mul,mono_eval,eval_X,Fin.snoc_last]
  let n := e (Fin.last k)
  let c := ∏ i, t i ^ e i.castSucc
  change HasDerivAt (fun y => (a / (n+1) * c) * y^n * y) ((a*c)*x^n) x
  have hd := (hasDerivAt_pow (n+1) x).const_mul (a / (n+1)*c)
  have he : a / (n+1)*c * ((↑(n+1) : ℝ)*x^((n+1)-1)) = a*c*x^n := by
    rw [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
    field_simp
  rw [he] at hd
  simpa only [pow_succ,mul_assoc] using hd

theorem primitive_deriv (x : ℝ) :
    HasDerivAt (integrand (primitive p) t) (integrand p t x) x := by
  have hd := HasDerivAt.fun_sum (u := p.support)
    (fun e _ => term_deriv t e (p.coeff e) x)
  simp only [← map_sum,← p.as_sum] at hd
  exact hd

def slice : Polynomial ℝ :=
  eval₂ Polynomial.C (Fin.snoc (fun i => Polynomial.C (t i)) Polynomial.X) p

theorem slice_eval (x : ℝ) : (slice p t).eval x = integrand p t x := by
  let φ := Polynomial.evalRingHom x
  change φ (eval₂ Polynomial.C _ p) = _
  rw [eval₂_comp_left]
  have h₁ : φ.comp Polynomial.C = RingHom.id ℝ := by ext; simp [φ]
  have h₂ : φ ∘ Fin.snoc (fun i => Polynomial.C (t i)) Polynomial.X = Fin.snoc t x := by
    funext i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp [φ]
    · simp [φ]
  rw [h₁,h₂,eval₂_id]
  rfl

theorem continuous_integrand : Continuous (integrand p t) := by
  rw [← funext (slice_eval p t)]
  exact (slice p t).continuous

end Line


end SharpPeriods.Volumes
