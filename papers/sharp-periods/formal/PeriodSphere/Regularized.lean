module

public import PeriodSphere.Substitute
public import PeriodSphere.Section
public import PeriodConverse.Primitive

@[expose] public section

/-!
# An affine algebraic family for regularized sign moments
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Sphere

open SharpLN.LN Set MeasureTheory Boxes Cycles Cycles.Chains Cycles.Transport
open scoped Classical Topology

open MvPolynomial
open Converse (reg)

namespace Regularized

variable {k n q : ℕ} (p : Fin q → RPoly (k+n)) (H : RPoly q)

def factor (i : Fin (n+1+q)) : MvPolynomial (Variable (k+1) n (n+1+q)) ℂ :=
  rename Sum.inl (target p i) * X (.inr i)

/-- The first n+1 denominators regularize the sphere coordinates.
The remaining q denominators regularize the input tests. -/
def model : System (k+1) n (n+1+q) where
  D i := X (.inl (Fin.last k)) ^ 2 + target p i ^ 2
  H := C (((2 : ℂ) ^ (n+1))⁻¹) * (∏ i : Fin (n+1), factor p (Fin.castAdd q i)) *
    substPoly (fun j : Fin q => factor p (Fin.natAdd (n+1) j)) H

theorem denom_eq (s : RealSpace (k+1)) (y : RealSpace (n+1)) (i : Fin (n+1+q)) :
    (model p H).denom (extendReal s) (extendReal y) i =
      ((s (Fin.last k)^2 + reading p s y i ^ 2 : ℝ) : ℂ) := by
  simp only [System.denom,model,eval_add,eval_pow,eval_X,Sum.elim_inl,eval_target,Complex.ofReal_add,
    Complex.ofReal_pow]
  rfl

theorem valid {s : RealSpace (k+1)} (hs : s ∈ Volumes.radii k) : real s ∈ (model p H).branch := by
  change 0 < s (Fin.last k) at hs
  intro y _ i
  rw [read_real,denom_eq,Complex.ofReal_re]
  positivity

theorem eval_factor {s : RealSpace (k+1)} (hs : s ∈ Volumes.radii k) (y : RealSpace (n+1))
    (i : Fin (n+1+q)) :
    eval (assign (extendReal s) ((model p H).point (extendReal s) y)) (factor p i) =
      (reg (s (Fin.last k)) (reading p s y i) : ℂ) := by
  change 0 < s (Fin.last k) at hs
  rw [factor,eval_mul,eval_rename,eval_X]
  simp only [Function.comp_def,assign,Sum.elim_inl,Sum.elim_inr,System.Y_point,System.Z_point,denom_eq,
    root_real (show 0 < s (Fin.last k)^2+reading p s y i^2 by positivity)]
  rw [eval_target,reg,div_eq_mul_inv,Complex.ofReal_mul]

theorem weight_eq {s : RealSpace (k+1)} (hs : s ∈ Volumes.radii k) (y : RealSpace (n+1)) :
    (model p H).weight (extendReal s) ((model p H).point (extendReal s) y) =
      ((2 : ℂ) ^ (n+1))⁻¹ * (↑(∏ i, reg (s (Fin.last k)) (y i)) : ℂ) *
        ↑(eval (Converse.sample p (Fin.init s) (s (Fin.last k)) (coord y)) H) := by
  let v := assign (extendReal s) ((model p H).point (extendReal s) y)
  have h₁ (i : Fin (n+1)) : eval v (factor p (Fin.castAdd q i)) = (reg (s (Fin.last k)) (y i) : ℂ) := by
    rw [show eval v _ = _ from eval_factor p H hs y _,reading,Fin.append_left]
  have h₂ (j : Fin q) : eval v (factor p (Fin.natAdd (n+1) j)) =
      (Converse.sample p (Fin.init s) (s (Fin.last k)) (coord y) j : ℂ) := by
    rw [show eval v _ = _ from eval_factor p H hs y _,reading,Fin.append_right]
    rfl
  change eval v ((model p H).H) = _
  simp only [model,eval_mul,eval_C,map_prod,h₁,Complex.ofReal_prod,eval_subst h₂ H]

end Regularized
end SharpPeriods.Sphere
