import Short.LanguageStatement
import Mathlib.Analysis.Calculus.Deriv.Basic

/-! A graph-first statement of the theorem. The ordered real field,
all restricted analytic graphs and full real exponential are fixed. -/
noncomputable section
namespace Short

@[instance_reducible] def graphStructure (G : ℝ → ℝ → Prop) : language.Structure ℝ where
  funMap
    | .add, x => x 0 + x 1
    | .mul, x => x 0 * x 1
  RelMap
    | .lt, x => x 0 < x 1
    | .exp, x => x 1 = Real.exp (x 0)
    | .inverse, x => G (x 0) (x 1)
    | .analytic h _, x => Fin.tail x ∈ Set.Icc (-1) 1 ∧ x 0 = h (Fin.tail x)

def GraphOMinimal (G : ℝ → ℝ → Prop) : Prop :=
  letI := graphStructure G
  ∀ s : Set ℝ, (Set.univ : Set ℝ).Definable₁ language s →
    ∃ (n : ℕ) (U : Fin n → Set ℝ), s = ⋃ i, U i ∧
      ∀ i, (∃ x, U i = {x}) ∨ (∃ x y, U i = Set.Ioo x y) ∨
        (∃ y, U i = Set.Iio y) ∨ (∃ x, U i = Set.Ioi x) ∨ U i = Set.univ

def TetrationOMinimal (T : ℝ → ℝ) : Prop :=
  GraphOMinimal (fun t x => -2 < t ∧ T t = x)

theorem graph_of_inverse {G : ℝ → ℝ → Prop} {A : ℝ → ℝ}
    (h : ∀ t x, G t x ↔ A x = t) (ho : OMinimal A) : GraphOMinimal G := by
  have he : graphStructure G = structureOf A := by
    ext n f x
    · cases f <;> rfl
    · cases f <;> first | rfl | exact h _ _
  unfold GraphOMinimal
  rw [he]
  exact ho

/-- The exact hypotheses for the real-analytic Abel theorem. -/
def AbelTheorem : Prop :=
  ∀ A : ℝ → ℝ, (∀ x, AnalyticAt ℝ A x) → (∀ x, 0 < deriv A x) →
    A 1 = 0 → (∀ x, A (Real.exp x) = A x + 1) →
    GraphOMinimal (fun t x => A x = t)

/-- A real-variable theorem stated directly in terms of tetration. -/
def RealTetrationTheorem : Prop :=
  ∀ T : ℝ → ℝ, T 0 = 1 → (∀ t, -2 < t → T (t+1) = Real.exp (T t)) →
    (∀ t ∈ Set.Icc (0 : ℝ) 1, AnalyticAt ℝ T t ∧ 0 < deriv T t) →
    TetrationOMinimal T

/-- Sufficient data for applying the theorem to Kneser's normalized
solution. Complex injectivity is needed only on the given part of
the fundamental region. No growth or o-minimality hypotheses occur. -/
def KneserTheorem : Prop :=
  ∀ A T : ℝ → ℝ, (∀ x, AnalyticAt ℝ A x) → A 1 = 0 →
    (∀ x, A (Real.exp x) = A x + 1) →
    (∃ (a : ℝ) (F : ℂ → ℂ), 0 < a ∧
      AnalyticOnNhd ℂ F {z : ℂ | a ≤ z.re ∧ ‖z‖ < Real.exp a} ∧
      Set.InjOn F (insert (Real.exp a : ℂ) {z : ℂ | a ≤ z.re ∧ ‖z‖ < Real.exp a}) ∧
      ∀ x : ℝ, F x = A x) →
    (∀ x, T (A x) = x) →
    Set.range A = Set.Ioi (-2) ∧ T 0 = 1 ∧
      (∀ t, -2 < t → T (t+1) = Real.exp (T t)) ∧ TetrationOMinimal T

def TransexponentialTheorem : Prop :=
  ∃ T : ℝ → ℝ, T 0 = 1 ∧ (∀ t, -2 < t → T (t+1) = Real.exp (T t)) ∧
    (∀ t, -2 < t → AnalyticAt ℝ T t ∧ 0 < deriv T t) ∧
    (∀ t, t ≤ -2 → T t = 0) ∧
    (∀ n : ℕ, ∃ b : ℝ, ∀ t, b ≤ t → Real.exp^[n] t < T t) ∧
    TetrationOMinimal T

end Short
