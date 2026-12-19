module

public import SharpLN.RayExit
public import SharpLN.PhaseRegular
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Coordinates for a real target level and a point of the cut

At the distinguished index, use the real part for the target level
and the imaginary part for the angle. This keeps the source and
target dimensions equal when applying the Jacobian theorem.
-/

namespace SharpLN.Annular.Ray

open Function

noncomputable section

set_option autoImplicit false

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) (r : ℝ)

omit [Fintype ι] in
theorem rows_zero (v : V ι) : Phase.rows i 1 v = 0 ↔ v = line i (v i).re := by
  constructor
  · intro h
    have him (j : ι) : (v j).im = 0 := by simpa [Phase.rows] using congrFun h (.inl j)
    funext j
    by_cases he : j = i
    · subst j
      simp only [line_apply]
      exact Complex.ext rfl (him i)
    · have hre : (v j).re = 0 := congrFun h (.inr ⟨j, he⟩)
      rw [line, Pi.single_eq_of_ne he]
      exact Complex.ext hre (him j)
  · intro h
    rw [h]
    funext k
    cases k with
    | inl j => by_cases he : j = i <;> simp [Phase.rows, line, he]
    | inr j => simp [Phase.rows, line, j.property]

def aim : V ι →L[ℝ] V ι :=
  ContinuousLinearMap.pi fun j => if j = i then
    Complex.ofRealCLM.comp (Complex.reCLM.comp (ContinuousLinearMap.proj i)) else 0

omit [Fintype ι] in
theorem aim_eq (z : V ι) : aim i z = line i (z i).re := by
  funext j
  by_cases hj : j = i <;> simp [aim, line, hj]

def circle (y : V ι) : V ι :=
  update y i ((r : ℂ) * Complex.exp ((y i).im * Complex.I))

def angle : V ι →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (Complex.imCLM.comp (ContinuousLinearMap.proj i))

def tangent (y : V ι) : V ι →L[ℝ] V ι :=
  ContinuousLinearMap.pi fun j => if j = i then
    (circle i r y i * Complex.I) • angle i else ContinuousLinearMap.proj j

theorem circle_deriv (y : V ι) : HasFDerivAt (circle i r) (tangent i r y) y := by
  apply hasFDerivAt_pi.mpr
  intro j
  by_cases hj : j = i
  · subst j
    simp only [circle, update_self, ↓reduceIte]
    have h := (((angle i).hasFDerivAt (x := y)).mul_const Complex.I).cexp.const_mul (r : ℂ)
    simpa only [smul_smul, mul_assoc, angle, ContinuousLinearMap.comp_apply,
      Complex.ofRealCLM_apply, Complex.imCLM_apply, ContinuousLinearMap.proj_apply] using h
  · simp only [circle, update_of_ne hj, ite_eq_right hj]
    exact hasFDerivAt_apply j y

omit [Fintype ι] in
theorem circle_surj (x : V ι) (hx : ‖x i‖ = r) (t : ℝ) :
    ∃ y : V ι, circle i r y = x ∧ aim i y = line i t := by
  refine ⟨update x i ⟨t, (x i).arg⟩, ?_, by simp [aim_eq]⟩
  simp only [circle, update_self, ← hx, Complex.norm_mul_exp_arg_mul_I]
  simp

omit [Fintype ι] in
theorem tangent_surj (y v : V ι) (hy : circle i r y i ≠ 0)
    (hv : (v i / circle i r y i).re = 0) (t : ℝ) :
    ∃ w : V ι, tangent i r y w = v ∧ aim i w = line i t := by
  let a := v i / circle i r y i
  refine ⟨update v i ⟨t, a.im⟩, ?_, by simp [aim_eq]⟩
  funext j
  by_cases he : j = i
  · subst j
    have h : (a.im : ℂ) * Complex.I = a := by
      have := Complex.re_add_im a
      rw [show a.re = 0 from hv] at this
      simpa using this
    simp only [tangent, ContinuousLinearMap.pi_apply, ↓reduceIte, smul_apply, angle,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, update_self, smul_eq_mul]
    change circle i r y i * Complex.I * (a.im : ℂ) = v i
    rw [mul_assoc, mul_comm Complex.I, h, mul_comm]
    exact div_mul_cancel₀ _ hy
  · simp [tangent, he]

end

end SharpLN.Annular.Ray
