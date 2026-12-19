module

public import PeriodSphere.Complex

@[expose] public section

/-!
# Polynomial equations of the simultaneous affine cover
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Sphere

open SharpLN.LN Set MeasureTheory Boxes Cycles Cycles.Chains Cycles.Transport
open scoped Classical Topology

open MvPolynomial

variable {α E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : E → α → ℂ}

theorem smooth_eval (p : MvPolynomial α ℂ) (h : ∀ i, ContDiff ℂ ⊤ (fun x => f x i)) :
    ContDiff ℂ ⊤ (fun x => eval (f x) p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp only [eval_C]; exact contDiff_const
  | add _ _ h₁ h₂ => simp only [eval_add]; exact h₁.add h₂
  | mul_X _ i ih => simp only [eval_mul,eval_X]; exact ih.mul (h i)

variable {a n q : ℕ}

abbrev arity (n q : ℕ) := n+1+q
abbrev Label (a n : ℕ) := Fin a ⊕ Fin (n+1)
abbrev Variable (a n q : ℕ) := Label a n ⊕ Fin q
abbrev Point (n q : ℕ) := CSpace (arity n q)
abbrev Ambient (n q : ℕ) := Space (arity n q)

def Y (x : Point n q) (i : Fin (n+1)) := x (Fin.castAdd q i)
def Z (x : Point n q) (i : Fin q) := x (Fin.natAdd (n+1) i)

@[simp] theorem Y_append (y : CSpace (n+1)) (z : CSpace q) : Y (Fin.append y z) = y := by
  funext i; exact Fin.append_left _ _ _
@[simp] theorem Z_append (y : CSpace (n+1)) (z : CSpace q) : Z (Fin.append y z) = z := by
  funext i; exact Fin.append_right _ _ _

theorem recover (x : Point n q) : Fin.append (Y x) (Z x) = x := by
  funext i
  induction i using Fin.addCases with
  | left i => rw [Fin.append_left]; rfl
  | right i => rw [Fin.append_right]; rfl

def assign (s : CSpace a) (x : Point n q) : Variable a n q → ℂ := Sum.elim (Sum.elim s (Y x)) (Z x)

/-- Polynomial denominators on the quadric and a polynomial
weight on their simultaneous inverse-square-root cover. -/
structure System (a n q : ℕ) where
  D : Fin q → MvPolynomial (Label a n) ℂ
  H : MvPolynomial (Variable a n q) ℂ

namespace System

variable (P : System a n q)

def denom (s : CSpace a) (y : CSpace (n+1)) (j : Fin q) := eval (Sum.elim s y) (P.D j)

def weight (s : CSpace a) (x : Point n q) := eval (assign s x) P.H

def system (s : CSpace a) (x : Point n q) : CSpace (q+1) :=
  Fin.cons (∑ i, Y x i ^ 2) (fun j => Z x j ^ 2 * P.denom s (Y x) j)

def eqns : Fin (q+1) → MvPolynomial (Variable a n q) ℂ :=
  Fin.cons (∑ i, X (.inl (.inr i)) ^ 2) (fun j => X (.inr j) ^ 2 * rename Sum.inl (P.D j))

theorem system_eq (s : CSpace a) (x : Point n q) (i : Fin (q+1)) :
    P.system s x i = eval (assign s x) (P.eqns i) := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [system,eqns,assign]
  simp [system,eqns,assign,denom,eval_rename,Function.comp_def]

def bundle : Bundle (Space a) (Ambient n q) :=
  ⟨fun s => {x | P.system (read s) (read x) = 1},fun _ => ∅⟩

end System
end SharpPeriods.Sphere
