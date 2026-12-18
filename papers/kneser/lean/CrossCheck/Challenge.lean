import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.ModelTheory.Definability

noncomputable section
open Set
namespace KneserChallenge
set_option autoImplicit false

/-- Both edges are included. The two fixed points are removed. -/
def region (L : ℂ) : Set ℂ :=
  {z | L.re ≤ z.re ∧ ‖z‖ ≤ ‖L‖ ∧ z ≠ L ∧ z ≠ star L}

/-- The complex map agrees with Ψ on the real interval of the initial region. -/
def Coordinate (Ψ : ℝ → ℝ) : Prop :=
  Ψ 1 = 2 ∧ (∀ x, AnalyticAt ℝ Ψ x) ∧ (∀ x, Ψ (Real.exp x) = Ψ x + 1) ∧
  ∃ (L : ℂ) (F : ℂ → ℂ),
    Complex.exp L = L ∧ 0 < L.im ∧ L.im < Real.pi ∧
    AnalyticOnNhd ℂ F (region L) ∧ InjOn F (region L) ∧
    (∀ x ∈ Icc L.re (Real.exp L.re), F (x : ℂ) = (Ψ x : ℂ)) ∧
    (∀ z : ℂ, z.re = L.re → ‖z‖ < ‖L‖ → F (Complex.exp z) = F z + 1)

/-- Only the strictly upper part has a univalence hypothesis. -/
def UpperCoordinate (Ψ : ℝ → ℝ) : Prop :=
  Ψ 1 = 2 ∧ (∀ x, AnalyticAt ℝ Ψ x) ∧ (∀ x, Ψ (Real.exp x) = Ψ x + 1) ∧
  ∃ (L : ℂ) (F : ℂ → ℂ),
    Complex.exp L = L ∧ 0 < L.im ∧ L.im < Real.pi ∧
    AnalyticOnNhd ℂ F (region L) ∧
    (∀ x ∈ Icc L.re (Real.exp L.re), F (x : ℂ) = (Ψ x : ℂ)) ∧
    StrictMonoOn Ψ (Icc L.re (Real.exp L.re)) ∧
    (∀ z ∈ region L, F (star z) = star (F z)) ∧
    (∀ z ∈ region L, 0 < z.im → 0 < (F z).im) ∧
    InjOn F {z ∈ region L | 0 < z.im} ∧
    (∀ z : ℂ, z.re = L.re → ‖z‖ < ‖L‖ → 0 < z.im → F (Complex.exp z) = F z + 1)

def Inverse (Ψ T : ℝ → ℝ) : Prop :=
  (∀ t, -2 < t → T t = Function.invFun Ψ (t + 2)) ∧
  (∀ t, t ≤ -2 → T t = 0)

def halfIterate (Ψ T : ℝ → ℝ) (x : ℝ) : ℝ := T (Ψ x - 2 + 1/2)

inductive FunctionSymbol : ℕ → Type
  | constant (c : ℝ) : FunctionSymbol 0
  | plus : FunctionSymbol 2
  | times : FunctionSymbol 2
  | minus : FunctionSymbol 1
  | exp : FunctionSymbol 1
  | restricted {n : ℕ} (f : (Fin n → ℝ) → ℝ)
      (hf : AnalyticOnNhd ℝ f (Icc (-1) 1)) : FunctionSymbol n
  | tet : FunctionSymbol 1

inductive RelationSymbol : ℕ → Type
  | lt : RelationSymbol 2

def language : FirstOrder.Language := ⟨FunctionSymbol, RelationSymbol⟩

@[instance_reducible] def expansion (T : ℝ → ℝ) : language.Structure ℝ where
  funMap
    | .constant c, _ => c
    | .plus, v => v 0 + v 1
    | .times, v => v 0 * v 1
    | .minus, v => -v 0
    | .exp, v => Real.exp (v 0)
    | .restricted f _, v => (Icc (-1) 1).indicator f v
    | .tet, v => T (v 0)
  RelMap
    | .lt, v => v 0 < v 1

/-- Mathlib's unary definability allows arbitrary formulas with parameters in `univ`. -/
def OMinimal (T : ℝ → ℝ) : Prop :=
  letI := expansion T
  ∀ s : Set ℝ, (univ : Set ℝ).Definable₁ language s →
    ∃ (n : ℕ) (U : Fin n → Set ℝ), s = ⋃ i, U i ∧
      ∀ i, (∃ x, U i = {x}) ∨ (∃ x y, U i = Ioo x y) ∨
        (∃ y, U i = Iio y) ∨ (∃ x, U i = Ioi x) ∨ U i = univ

def Statement : Prop :=
  (∃! Ψ, Coordinate Ψ) ∧
  (∀ Ψ, UpperCoordinate Ψ ↔ Coordinate Ψ) ∧
  ∀ Ψ, Coordinate Ψ →
    StrictMono Ψ ∧ range Ψ = Ioi 0 ∧
    (∃! T, Inverse Ψ T) ∧
    ∀ T, Inverse Ψ T →
      (∀ t, -2 < t → Ψ (T t) = t + 2) ∧ (∀ x, T (Ψ x - 2) = x) ∧
      T 0 = 1 ∧ (∀ t, -2 < t → T (t + 1) = Real.exp (T t)) ∧
      (∀ t, -2 < t → AnalyticAt ℝ T t ∧ 0 < deriv T t) ∧
      halfIterate Ψ T ∘ halfIterate Ψ T = Real.exp ∧
      (∀ (n : ℕ) (t : ℝ), 5 * (n : ℝ) + 1 ≤ t → Real.exp^[n] t < T t) ∧ OMinimal T

end KneserChallenge
