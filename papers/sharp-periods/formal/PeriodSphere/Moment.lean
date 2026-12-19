module

public import PeriodSphere.Regularized
public import PeriodSphere.Integral
public import PeriodConverse.Equivalent

@[expose] public section

/-!
# The normalized absolute period equals the regularized sign moment
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Sphere

open SharpLN.LN Set MeasureTheory Boxes Cycles Cycles.Chains Cycles.Transport
open scoped Classical Topology

open Converse (reg damp kernel moment)

namespace Regularized

variable {k n q : ℕ} (p : Fin q → RPoly (k+n)) (H : RPoly q)

theorem coord_eq (e : Orthant n) {x : RealSpace n} (hx : x ∈ simplex n) :
    coord (orthant e (bary x)) = x := by
  funext i
  rw [coord,orthant_sq e _ (((bary_mem _).mpr hx).1 _),bary,Fin.cons_succ]

theorem reg_unit (δ t : ℝ) (b : Bool) : reg δ (unit b * t) = unit b * reg δ t := by
  simp only [reg,mul_pow,unit_sq,one_mul,mul_div_assoc]

theorem damp_eq (δ : ℝ) (x : RealSpace n) (e : Orthant n) :
    ∏ i, reg δ (orthant e (bary x) i) = orientation e * damp δ x := by
  simp only [orthant,reg_unit,Finset.prod_mul_distrib,orientation,damp]

theorem integrand_eq {s : RealSpace (k+1)} (hs : s ∈ Volumes.radii k) (e : Orthant n)
    {x : RealSpace n} (hx : x ∈ simplex n) :
    (orientation e : ℂ) * (model p H).integrand (extendReal s) e x =
      ((2 : ℂ) ^ (n+1))⁻¹ * (kernel p H s x : ℂ) := by
  rw [System.integrand,weight_eq p H hs,coord_eq e hx,damp_eq,kernel,Complex.ofReal_mul,Complex.ofReal_mul]
  have ho : (orientation e : ℂ) ^ 2 = 1 := by rw [← Complex.ofReal_pow,orientation_sq,Complex.ofReal_one]
  linear_combination (((2 : ℂ) ^ (n+1))⁻¹ * (damp (s (Fin.last k)) x : ℂ) *
    (MvPolynomial.eval (Converse.sample p (Fin.init s) (s (Fin.last k)) x) H : ℂ)) * ho

theorem chart_integral {s : RealSpace (k+1)} (hs : s ∈ Volumes.radii k) (e : Orthant n) :
    (orientation e : ℂ) * (∫ x in simplex n, (model p H).integrand (extendReal s) e x) =
      ((2 : ℂ) ^ (n+1))⁻¹ * (moment p H s : ℂ) := by
  rw [← integral_const_mul]
  calc
    _ = ∫ x in simplex n, ((2 : ℂ) ^ (n+1))⁻¹ * (kernel p H s x : ℂ) :=
      setIntegral_congr_fun (compact_simplex n).isClosed.measurableSet (fun _ hx => integrand_eq p H hs e hx)
    _ = _ := by rw [integral_const_mul,integral_complex_ofReal]; rfl

theorem period_moment {s : RealSpace (k+1)} (hs : s ∈ Volumes.radii k) :
    (model p H).period (extendReal s) = (moment p H s : ℂ) := by
  simp only [System.period,chart_integral p H hs,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have he : Fintype.card (Orthant n) = 2 ^ (n+1) := by simp [Orthant]
  rw [he,Nat.cast_pow,Nat.cast_ofNat,← mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ (by norm_num)),one_mul]

/-- An ordinary, absolute singular class computes each regularized
sign moment with no auxiliary term. -/
theorem evaluates {s : RealSpace (k+1)} (hs : s ∈ Volumes.radii k) :
    (model p H).pairing.value (real s) ((model p H).cycle ⟨real s,valid p H hs⟩) =
      (moment p H s : ℂ) := by
  rw [System.period_eq _ ⟨real s,valid p H hs⟩,read_real,period_moment p H hs]

end Regularized
end SharpPeriods.Sphere
