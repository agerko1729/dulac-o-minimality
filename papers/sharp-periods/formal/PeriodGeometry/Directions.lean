module

public import PeriodGeometry.Reflection
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.Deriv.Pi

@[expose] public section

/-!
# Complex coordinate differentiation

Work with the directional derivative as a Fréchet derivative
applied to a coordinate vector. On holomorphic functions the
coordinate derivatives commute and agree with slice derivatives.
-/

noncomputable section

set_option autoImplicit false

open SharpLN.LN Set Filter
open scoped Topology

namespace SharpPeriods.Horizontal

variable {n : ℕ} {U : Set (Space n)} {x : Space n}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

def direction (j : Fin n) (f : Space n → E) (x : Space n) : E :=
  fderiv ℂ f x (Pi.single j 1)

theorem slice_deriv {f : Space n → E} (hf : DifferentiableAt ℂ f x) (j : Fin n) :
    HasDerivAt (fun t => f (Function.update x j t)) (direction j f x) (x j) := by
  have h : HasFDerivAt f (fderiv ℂ f x) (Function.update x j (x j)) := by
    rw [Function.update_eq_self]
    exact hf.hasFDerivAt
  exact h.comp_hasDerivAt (x j) (hasDerivAt_update x j (x j))

theorem direction_congr {f g : Space n → E} (he : f =ᶠ[𝓝 x] g) (j : Fin n) :
    direction j f x = direction j g x := by
  unfold direction
  rw [he.fderiv_eq]

theorem direction_analytic [CompleteSpace E] {f : Space n → E} (hf : AnalyticAt ℂ f x) (j : Fin n) :
    AnalyticAt ℂ (direction j f) x :=
  ((ContinuousLinearMap.apply ℂ E (Pi.single j 1 : Space n)).analyticAt _).comp hf.fderiv

private theorem direction_direction [CompleteSpace E] {f : Space n → E}
    (hf : AnalyticAt ℂ f x) (i j : Fin n) :
    direction i (direction j f) x = fderiv ℂ (fderiv ℂ f) x (Pi.single i 1) (Pi.single j 1) := by
  let L := ContinuousLinearMap.apply ℂ E (Pi.single j 1 : Space n)
  have h := L.hasFDerivAt.comp x hf.fderiv.differentiableAt.hasFDerivAt
  change fderiv ℂ (L ∘ fderiv ℂ f) x _ = _
  rw [h.fderiv]
  rfl

theorem direction_swap [CompleteSpace E] {f : Space n → E}
    (hf : AnalyticAt ℂ f x) (i j : Fin n) :
    direction i (direction j f) x = direction j (direction i f) x := by
  rw [direction_direction hf, direction_direction hf]
  exact hf.contDiffAt.isSymmSndFDerivAt_of_omega _ _

theorem direction_eq_of_slice {f : Space n → E} (hf : DifferentiableAt ℂ f x) (j : Fin n)
    {v : E} (h : HasDerivAt (fun t => f (Function.update x j t)) v (x j)) :
    direction j f x = v := (slice_deriv hf j).unique h

theorem proj_analytic (j : Fin n) (x : Space n) : AnalyticAt ℂ (fun v : Space n => v j) x :=
  (ContinuousLinearMap.proj (R := ℂ) j).analyticAt x

theorem direction_proj (j : Fin n) (x : Space n) : direction j (fun v : Space n => v j) x = 1 := by
  apply direction_eq_of_slice (proj_analytic j x).differentiableAt
  simp only [Function.update_self]
  exact hasDerivAt_id _

theorem direction_mul {f g : Space n → ℂ} (hf : DifferentiableAt ℂ f x) (hg : DifferentiableAt ℂ g x)
    (j : Fin n) : direction j (fun y => f y * g y) x = direction j f x * g x + f x * direction j g x := by
  have h := (slice_deriv hf j).mul (slice_deriv hg j)
  rw [Function.update_eq_self] at h
  exact direction_eq_of_slice (hf.mul hg) j h

end SharpPeriods.Horizontal