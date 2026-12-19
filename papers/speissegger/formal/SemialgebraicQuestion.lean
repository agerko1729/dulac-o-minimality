module

public import Mathlib.Basic.Sign.Basic
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Basic.Real.Basic

/-!
# Semialgebraic sets in real vector spaces

The tests are polynomial expressions in linear coordinates, with real
constants. The only set operations in the definition are intersection and
complement. In particular the definition contains no projection rule.
-/

@[expose] public section
noncomputable section

namespace Speissegger.Orders
open SignType
set_option autoImplicit false

variable {X : Type} [AddCommGroup X] [Module ℝ X]

inductive Poly : (X → ℝ) → Prop where
  | const (a : ℝ) : Poly (fun _ => a)
  | linear (l : X →ₗ[ℝ] ℝ) : Poly l
  | add {f g : X → ℝ} : Poly f → Poly g → Poly (fun x => f x + g x)
  | mul {f g : X → ℝ} : Poly f → Poly g → Poly (fun x => f x * g x)

/-- A finite Boolean combination of polynomial equations and strict inequalities. -/
inductive Semialgebraic : Set X → Prop where
  | test {f : X → ℝ} (hf : Poly f) (v : SignType) : Semialgebraic {x | sign (f x) = v}
  | neg {P : X → Prop} : Semialgebraic P → Semialgebraic (fun x => ¬ P x)
  | both {P Q : X → Prop} : Semialgebraic P → Semialgebraic Q →
      Semialgebraic (fun x => P x ∧ Q x)

end Speissegger.Orders
