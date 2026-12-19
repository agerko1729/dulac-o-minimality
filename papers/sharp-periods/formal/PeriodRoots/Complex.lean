module

public import PeriodConnection.Integrals
public import SharpLN.OrdinaryPolynomial
public import PeriodGeometry.MatrixExp

@[expose] public section

/-!
# Complex polynomial numerators for real integrals

Extend a real-linear polynomial functional complex linearly.
Real and imaginary coefficient maps commute with differentiation
and with multiplication by real polynomials.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Roots

open scoped BigOperators

open SharpLN.LN SharpPeriods.Exponential Finset MvPolynomial SharpLN.Ordinary

variable {m : ℕ}

abbrev RP (m : ℕ) := Connection.Poly m
abbrev CP (m : ℕ) := MvPolynomial (Fin m) ℂ

def up (m : ℕ) : RP m →+* CP m := MvPolynomial.map Complex.ofRealHom

def project (m : ℕ) (L : ℂ →L[ℝ] ℝ) : CP m →ₗ[ℝ] RP m where
  toFun := coeffs L
  map_add' p q := by ext e; simp [coeffs_apply]
  map_smul' t p := by
    ext e
    simpa [coeffs_apply] using L.map_smul t (p.coeff e)

theorem project_apply (L : ℂ →L[ℝ] ℝ) (p : CP m) (e : Fin m →₀ ℕ) :
    (project m L p).coeff e = L (p.coeff e) := coeffs_apply ..

theorem project_real (L : ℂ →L[ℝ] ℝ) (p : CP m) (q : RP m) :
    project m L (up m q * p) = q * project m L p := by
  apply MvPolynomial.funext
  intro x
  have he (f : CP m) : eval x (project m L f) = L (eval (liftReal x) f) := coeffs_eval ..
  have hu : eval (liftReal x) (up m q) = (eval x q : ℝ) := (map_eval Complex.ofRealHom x q).symm
  rw [he,eval_mul,eval_mul,he,hu,← Complex.real_smul,map_smul,smul_eq_mul]

theorem project_right (L : ℂ →L[ℝ] ℝ) (p : CP m) (q : RP m) :
    project m L (p * up m q) = project m L p * q := by
  rw [mul_comm,project_real,mul_comm]

theorem project_deriv (L : ℂ →L[ℝ] ℝ) (p : CP m) (i : Fin m) :
    project m L (pderiv i p) = pderiv i (project m L p) := by
  ext e
  simp only [project_apply,coeff_pderiv]
  simpa only [nsmul_eq_mul,Nat.cast_add_one,mul_comm] using
    (map_nsmul L (e i+1) (p.coeff (e + Finsupp.single i 1)))

def rp (m : ℕ) := project m Complex.reCLM

def ip (m : ℕ) := project m Complex.imCLM

theorem rp_scale (z : ℂ) (p : CP m) : rp m (z • p) = z.re • rp m p - z.im • ip m p := by
  ext e
  simp [rp,ip,project_apply,Complex.mul_re]

theorem ip_scale (z : ℂ) (p : CP m) : ip m (z • p) = z.re • ip m p + z.im • rp m p := by
  ext e
  simp [rp,ip,project_apply,Complex.mul_im]

def lift (L : RP m →ₗ[ℝ] ℝ) : CP m →ₗ[ℂ] ℂ where
  toFun p := ⟨L (rp m p), L (ip m p)⟩
  map_add' _ _ := by apply Complex.ext <;> simp
  map_smul' z p := by
    rw [rp_scale,ip_scale]
    apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im,smul_eq_mul]

theorem lift_up (L : RP m →ₗ[ℝ] ℝ) (p : RP m) : lift L (up m p) = (L p : ℂ) := by
  have hr : rp m (up m p) = p := by ext e; simp [rp,project_apply,up,coeff_map]
  have hi : ip m (up m p) = 0 := by ext e; simp [ip,project_apply,up,coeff_map]
  apply Complex.ext <;> simp [lift,hr,hi]

end SharpPeriods.Roots
