module

public import PeriodBridge.Curvature
public import PeriodFlat.Directions

@[expose] public section

/-!
# Real solutions of the complexified equations

The equations in real coordinate directions suffice to obtain
the full pulled-back derivative needed for a horizontal germ.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Bridge

open scoped BigOperators

open SharpLN.LN SharpPeriods.Boxes Set Matrix MvPolynomial SharpPeriods.Horizontal

variable {n r : ℕ} {D : Data n r} {U : Set (RealSpace n)} {f : RealSpace n → RealSpace r}

def raised (f : RealSpace n → RealSpace r) : RealSpace n → Space r := fun x => liftReal (f x)

def inclusion (n : ℕ) : RealSpace n →L[ℝ] Space n :=
  ContinuousLinearMap.pi fun i => Complex.ofRealCLM.comp (ContinuousLinearMap.proj i)

theorem lift_derivative (x : RealSpace n) : HasFDerivAt liftReal (inclusion n) x :=
  (inclusion n).hasFDerivAt

variable (h : D.Solution U f) {x : RealSpace n} (hx : x ∈ U)

include h hx in
theorem raised_deriv (i : Fin r) :
    HasFDerivAt (fun y => raised f y i)
      (Complex.ofRealCLM.comp (fderiv ℝ (fun y => f y i) x)) x :=
  Complex.ofRealCLM.hasFDerivAt.comp x (h.diff x hx i).hasFDerivAt

include h hx in
theorem action (j : Fin n) (i : Fin r) :
    (left D j (liftReal x) *ᵥ raised f x) i = (Flat.dv j f x i : ℂ) := by
  have hn : eval x D.den ≠ 0 := h.valid hx
  have hm := congrFun (h.ode x hx j) i
  simp only [Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, Flat.evalM_apply] at hm
  rw [left_eq, smul_mulVec]
  simp only [Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, atMatrix_apply, at_real, raised]
  change (↑(eval x D.den) : ℂ)⁻¹ * ∑ k : Fin r, (↑(eval x (D.num j i k)) : ℂ) * (↑(f x k) : ℂ) = _
  simp only [← Complex.ofReal_mul, ← Complex.ofReal_sum, ← hm]
  rw [Complex.ofReal_mul, inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr hn)]

include h in
theorem interior_solves : Interior.Solves U (left D) (raised f) := by
  refine Interior.Solves.of_fderiv (fun _ hx i => (raised_deriv h hx i).differentiableAt)
    (fun x hx j i => ?_)
  rw [(raised_deriv h hx i).fderiv, action h hx]
  rfl

include h in
theorem horizontal (ho : IsOpen U) (hf : D.ZeroCurvature) :
    (ordinary D hf).RealSolution U liftReal (raised f) := by
  refine ⟨ho, fun _ hx => (base_real D _).mpr (h.valid hx), fun x _ => (lift_derivative x).differentiableAt,
    fun _ hx i => (raised_deriv h hx i).differentiableAt, fun x hx v => ?_⟩
  funext i
  rw [combine_act, realVector, (raised_deriv h hx i).fderiv, (lift_derivative x).fderiv]
  change (↑(fderiv ℝ (fun y => f y i) x v) : ℂ) = ∑ j, (↑(v j) : ℂ) * (left D j (liftReal x) *ᵥ raised f x) i
  simp_rw [action h hx]
  rw [Flat.fderiv_coords]
  simp only [_root_.sum_apply, _root_.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
    Complex.ofReal_sum, Complex.ofReal_mul, Flat.dv, mul_comm]

end SharpPeriods.Bridge
