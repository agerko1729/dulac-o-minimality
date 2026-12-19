module

public import PeriodGeometry.Interpolation
public import PeriodGeometry.MatrixPolynomial
public import PeriodGeometry.Matrices
public import PeriodGeometry.Flow

@[expose] public section

/-!
# Commuting logarithms of unit-circle monodromies

On each primary block use the principal argument and invert the
nilpotent series. Interpolation makes each logarithm a polynomial
in its own monodromy, so it commutes with all the others.
-/

noncomputable section

set_option autoImplicit false

open Matrix Polynomial SharpPeriods.Boxes

namespace SharpPeriods.Exponential

variable {r s : ℕ}

/-- The change in a log coordinate after one positive circuit. -/
def turn : ℂ := 2 * Real.pi * Complex.I

theorem turn_ne_zero : turn ≠ 0 := by
  exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero

def CircleSpectrum (M : Mat r) : Prop := ∀ a, (endo M).HasEigenvalue a → ‖a‖ = 1

private def principalArg (a : ℂ) : ℂ := (a.arg : ℂ) * Complex.I

private theorem principal_exp {a : ℂ} (h : ‖a‖ = 1) : Complex.exp (principalArg a) = a := by
  simpa [h, principalArg] using Complex.norm_mul_exp_arg_mul_I a

private theorem principal_bound (a : ℂ) :
    (turn⁻¹ * principalArg a).im = 0 ∧ |(turn⁻¹ * principalArg a).re| ≤ 1 := by
  have he : turn⁻¹ * principalArg a = ((a.arg / (2*Real.pi) : ℝ) : ℂ) := by
    unfold turn principalArg
    push_cast
    field_simp
  rw [he, Complex.ofReal_im, Complex.ofReal_re]
  refine ⟨rfl, ?_⟩
  rw [abs_div, abs_of_pos (show 0 < 2*Real.pi by positivity), div_le_one (by positivity)]
  exact abs_le.mpr ⟨by linarith [Complex.neg_pi_lt_arg a, Real.pi_pos],
    by linarith [Complex.arg_le_pi a, Real.pi_pos]⟩

private theorem primary_log {M : Mat r} {P : Poly} {a b : ℂ}
    (he : Complex.exp b = a) (hp : factor a ∣ P-C b)
    (ht : factor a^r ∣ truncated r (P-C b) - C (a⁻¹)*X) {v : Fin r → ℂ}
    (hv : v ∈ (endo M).maxGenEigenspace a) :
    NormedSpace.exp (aeval M P) *ᵥ v = M *ᵥ v := by
  let Q := P-C b
  have hvq : (aeval M Q)^r *ᵥ v = 0 := by
    rw [← map_pow]
    exact primary_killed hv (pow_dvd_pow_of_dvd hp _)
  have ht' : aeval M (truncated r Q) *ᵥ v = a⁻¹ • (M *ᵥ v) := by
    have h := primary_killed hv ht
    simpa only [map_sub, map_mul, aeval_scalar, aeval_X, smul_mul_assoc, one_mul, sub_mulVec,
      sub_eq_zero, smul_mulVec] using h
  have hn : a ≠ 0 := he ▸ Complex.exp_ne_zero _
  have hq : aeval M P = b • (1 : Mat r) + aeval M Q := by
    unfold Q
    rw [map_sub, aeval_scalar]
    abel
  rw [hq, Matrix.exp_add_of_commute _ _ ((Commute.one_left _).smul_left _),
    scalar_exp, he, ← mulVec_mulVec, smul_mulVec, one_mulVec, exp_truncated hvq, ht',
    smul_smul, mul_inv_cancel₀ hn, one_smul]

/-- A logarithm divided by the length of a circuit. Its eigenvalues
are real with absolute value at most one. -/
theorem polynomial_log (M : Mat r) (h : CircleSpectrum M) :
    ∃ P : Poly, NormedSpace.exp (turn • aeval M P) = M ∧ UnitSpectrum (aeval M P) := by
  cases r with
  | zero =>
    refine ⟨0,Subsingleton.elim _ _,fun _ ha => ?_⟩
    obtain ⟨v,_,hv⟩ := ha.exists_hasEigenvector
    exact (hv (Subsingleton.elim _ _)).elim
  | succ r =>
    obtain ⟨S,hS⟩ := eigenvalues M
    have hn a (ha : a ∈ S) : a ≠ 0 := by
      intro e
      simpa [e] using h a ((hS a).mp ha)
    obtain ⟨Q,hQ⟩ := fit_log S hn principalArg r
    let P := C turn⁻¹ * Q
    refine ⟨P, ?_, fun a ha => ?_⟩
    · have he : turn • aeval M P = aeval M Q := by
        unfold P
        rw [map_mul, aeval_scalar, smul_mul_assoc, one_mul, smul_smul, mul_inv_cancel₀ turn_ne_zero, one_smul]
      rw [he]
      refine eq_on_primary M _ _ fun a ha v hv => ?_
      obtain ⟨h₁,h₂⟩ := hQ a ((hS a).mpr ha)
      exact primary_log (principal_exp (h a ha)) h₁ h₂ hv
    · obtain ⟨b,hb,he⟩ := polynomial_eigenvalue M P ha
      obtain ⟨A,hA⟩ := (hQ b ((hS b).mpr hb)).1
      have hq : eval b Q = principalArg b := by
        have hh := congrArg (eval b) hA
        simpa [factor, sub_eq_zero] using hh
      rw [← he]
      simpa [P,hq] using principal_bound b

theorem commuting_logs (M : Fin s → Mat r) (hc : Commuting M)
    (hm : ∀ i, CircleSpectrum (M i)) :
    ∃ L : Fin s → Mat r, Commuting L ∧ (∀ i, UnitSpectrum (L i)) ∧
      ∀ i, NormedSpace.exp (turn • L i) = M i := by
  choose P hP he using fun i => polynomial_log (M i) (hm i)
  exact ⟨fun i => aeval (M i) (P i),fun i j => commute_polynomial (hc i j) _ _,he,hP⟩

end SharpPeriods.Exponential