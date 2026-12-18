import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.ModelTheory.Definability

/-!
The ordered real field with full exponential, the inverse graph of A,
and the graphs of all analytic restrictions to closed unit cubes.
The graph of a restriction is named only over its cube. Extension by
zero off the cube is first-order definable, as the cube is semialgebraic.
This statement file has only Mathlib dependencies.
-/

noncomputable section
namespace Short
set_option autoImplicit false

inductive Func : ℕ → Type
  | add : Func 2
  | mul : Func 2

inductive Rel : ℕ → Type
  | lt : Rel 2
  | exp : Rel 2
  | inverse : Rel 2
  | analytic {d : ℕ} (h : (Fin d → ℝ) → ℝ)
      (hh : AnalyticOnNhd ℝ h (Set.Icc (-1) 1)) : Rel (d + 1)

def language : FirstOrder.Language where
  Functions := Func
  Relations := Rel

@[instance_reducible] def structureOf (A : ℝ → ℝ) : language.Structure ℝ where
  funMap
    | .add, x => x 0 + x 1
    | .mul, x => x 0 * x 1
  RelMap
    | .lt, x => x 0 < x 1
    | .exp, x => x 1 = Real.exp (x 0)
    | .inverse, x => A (x 1) = x 0
    | .analytic h _, x => Fin.tail x ∈ Set.Icc (-1) 1 ∧ x 0 = h (Fin.tail x)

def OMinimal (A : ℝ → ℝ) : Prop :=
  letI := structureOf A
  ∀ s : Set ℝ, (Set.univ : Set ℝ).Definable₁ language s →
    ∃ (n : ℕ) (U : Fin n → Set ℝ), s = ⋃ i, U i ∧
      ∀ i, (∃ x, U i = {x}) ∨ (∃ x y, U i = Set.Ioo x y) ∨
        (∃ y, U i = Set.Iio y) ∨ (∃ x, U i = Set.Ioi x) ∨ U i = Set.univ

end Short
