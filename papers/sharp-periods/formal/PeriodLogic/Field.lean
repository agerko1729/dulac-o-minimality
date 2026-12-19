module

public import PeriodLogic.Matrix
public import PeriodLogic.Fractions
public import PeriodGeometry.LocalDisc

@[expose] public section

/-!
# An algebraic formula for logarithmic derivatives of fractions
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Logic

open scoped BigOperators

open SharpLN.LN SharpPeriods.Height SharpPeriods.Boxes Finset MvPolynomial Matrix SharpPeriods.AlgebraicChart SharpPeriods.Horizontal SharpPeriods.Exponential

open scoped Topology

variable {m n a : ℕ}

def velocity (E : Fin m → CPoly m) (i : Fin m) (z : Space m) : Space m :=
  fun k => evaluate E z i * (matrix E z)⁻¹ k i

def along (p : CPoly m) (z v : Space m) := ∑ k, eval z (pderiv k p) * v k

def logarithmic (E : Fin m → CPoly m) (i : Fin m) (f : Fraction m) (z : Space m) : ℂ :=
  let v := velocity E i z
  (along f.num z v - f.value z * along f.den z v) / eval z f.den

theorem velocity_eq (A : Affine n a) (i : Fin n) (z : Space (n+a)) :
    velocity A.eqs (i.castAdd a) z = A.field i z := by
  rw [Affine.field,Affine.tangent,Matrix.mulVec_single_one]
  rfl

theorem along_eq (p : CPoly m) (z v : Space m) :
    along p z v = fderiv ℂ (fun y => eval y p) z v := by
  rw [differential]
  simp only [along,direction_eval,mul_comm]

theorem logarithmic_eq (A : Affine n a) (i : Fin n) (f : Fraction (n+a)) {z : Space (n+a)}
    (hz : f.regular z) : logarithmic A.eqs (i.castAdd a) f z = A.logDeriv i f.value z := by
  let g := fun x => eval x f.den
  let q := fun x => eval x f.num
  have hf := (f.analytic hz).differentiableAt
  have hg : DifferentiableAt ℂ g z := (eval_analytic _ _).differentiableAt
  have hn : g z ≠ 0 := hz
  have he : (fun x => f.value x * g x) =ᶠ[𝓝 z] q :=
    (hg.continuousAt.eventually_ne hn).mono fun _ h => div_mul_cancel₀ _ h
  have hd := congrArg (fun p : Space (n+a) →L[ℂ] ℂ => p (A.field i z)) (he.fderiv_eq (𝕜 := ℂ))
  rw [fderiv_fun_mul hf hg,_root_.add_apply,_root_.smul_apply,_root_.smul_apply,smul_eq_mul,smul_eq_mul] at hd
  rw [logarithmic,velocity_eq,along_eq,along_eq,div_eq_iff hz]
  unfold Affine.logDeriv
  unfold g q at hd
  linear_combination -hd

end SharpPeriods.Logic
