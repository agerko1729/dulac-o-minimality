module

public import PeriodSphere.System

@[expose] public section

/-!
# Substitution of polynomial tests into sphere coordinates
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Sphere

open SharpLN.LN Set MeasureTheory Boxes Cycles Cycles.Chains Cycles.Transport
open scoped Classical Topology

open MvPolynomial

namespace Regularized

variable {ι κ : Type*}

/-- Substitute complex polynomials for the variables of a real polynomial. -/
def substPoly (g : ι → MvPolynomial κ ℂ) (p : MvPolynomial ι ℝ) : MvPolynomial κ ℂ :=
  eval₂ (C.comp Complex.ofRealHom) g p

theorem eval_subst {v : κ → ℂ} {u : ι → ℝ} {g : ι → MvPolynomial κ ℂ}
    (he : ∀ i, eval v (g i) = (u i : ℂ)) (p : MvPolynomial ι ℝ) :
    eval v (substPoly g p) = (eval u p : ℂ) := by
  unfold substPoly
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add _ _ h₁ h₂ => simp only [eval₂_add,eval_add,h₁,h₂,Complex.ofReal_add]
  | mul_X _ i h => simp only [eval₂_mul,eval₂_X,eval_mul,eval_X,he,h,Complex.ofReal_mul]

variable {k n q : ℕ}

def argument (k n : ℕ) : Fin (k+n) → MvPolynomial (Label (k+1) n) ℂ :=
  Fin.append (fun i => X (.inl i.castSucc)) (fun j => X (.inr j.succ) ^ 2)

def coord (y : RealSpace (n+1)) : RealSpace n := fun j => y j.succ ^ 2

def target (p : Fin q → RPoly (k+n)) : Fin (n+1+q) → MvPolynomial (Label (k+1) n) ℂ :=
  Fin.append (fun i => X (.inr i)) (fun j => substPoly (argument k n) (p j))

def reading (p : Fin q → RPoly (k+n)) (s : RealSpace (k+1)) (y : RealSpace (n+1)) : RealSpace (n+1+q) :=
  Fin.append y (fun j => eval (Fin.append (Fin.init s) (coord y)) (p j))

theorem eval_argument (s : RealSpace (k+1)) (y : RealSpace (n+1)) (i : Fin (k+n)) :
    eval (Sum.elim (extendReal s) (extendReal y)) (argument k n i) =
      ((Fin.append (Fin.init s) (coord y) i : ℝ) : ℂ) := by
  induction i using Fin.addCases <;> simp [argument,extendReal,coord,Fin.init]

theorem eval_target (p : Fin q → RPoly (k+n)) (s : RealSpace (k+1)) (y : RealSpace (n+1))
    (i : Fin (n+1+q)) :
    eval (Sum.elim (extendReal s) (extendReal y)) (target p i) = (reading p s y i : ℂ) := by
  induction i using Fin.addCases with
  | left i => simp [target,reading,extendReal]
  | right i =>
    rw [target,reading,Fin.append_right,Fin.append_right]
    exact eval_subst (eval_argument s y) (p i)

end Regularized
end SharpPeriods.Sphere
