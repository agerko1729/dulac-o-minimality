import Short.GraphStatement

/-! Total-function presentation of the expansion, with an explicit
constant symbol for every real number. -/
noncomputable section
namespace Short.Full

inductive Fn : ℕ → Type
  | real : ℝ → Fn 0
  | add : Fn 2
  | mul : Fn 2
  | neg : Fn 1
  | exp : Fn 1
  | tetration : Fn 1
  | analytic {n : ℕ} (f : (Fin n → ℝ) → ℝ)
      (hf : AnalyticOnNhd ℝ f (Set.Icc (-1) 1)) : Fn n

inductive Rel : ℕ → Type
  | lt : Rel 2

def lang : FirstOrder.Language where
  Functions := Fn
  Relations := Rel

@[instance_reducible] def model (T : ℝ → ℝ) : lang.Structure ℝ where
  funMap
    | .real r, _ => r
    | .add, x => x 0 + x 1
    | .mul, x => x 0 * x 1
    | .neg, x => -x 0
    | .exp, x => Real.exp (x 0)
    | .tetration, x => if -2 < x 0 then T (x 0) else 0
    | .analytic f _, x => (Set.Icc (-1) 1).indicator f x
  RelMap
    | .lt, x => x 0 < x 1

def OMinimal (T : ℝ → ℝ) : Prop :=
  letI := model T
  ∀ s : Set ℝ, (Set.univ : Set ℝ).Definable₁ lang s →
    ∃ (n : ℕ) (U : Fin n → Set ℝ), s = ⋃ i, U i ∧
      ∀ i, (∃ x, U i = {x}) ∨ (∃ x y, U i = Set.Ioo x y) ∨
        (∃ y, U i = Set.Iio y) ∨ (∃ x, U i = Set.Ioi x) ∨ U i = Set.univ

def RealTheorem : Prop :=
  ∀ T : ℝ → ℝ, T 0 = 1 → (∀ t, -2 < t → T (t+1) = Real.exp (T t)) →
    (∀ t ∈ Set.Icc (0 : ℝ) 1, AnalyticAt ℝ T t ∧ 0 < deriv T t) →
    OMinimal T

def KneserTheorem : Prop :=
  ∀ A T : ℝ → ℝ, (∀ x, AnalyticAt ℝ A x) → A 1 = 0 →
    (∀ x, A (Real.exp x) = A x + 1) →
    (∃ (a : ℝ) (F : ℂ → ℂ), 0 < a ∧
      AnalyticOnNhd ℂ F {z : ℂ | a ≤ z.re ∧ ‖z‖ < Real.exp a} ∧
      Set.InjOn F (insert (Real.exp a : ℂ) {z : ℂ | a ≤ z.re ∧ ‖z‖ < Real.exp a}) ∧
      ∀ x : ℝ, F x = A x) →
    (∀ x, T (A x) = x) → OMinimal T

/-- An unconditional existence assertion over the standard real field. -/
def TransexponentialTheorem : Prop :=
  ∃ T : ℝ → ℝ, T 0 = 1 ∧ (∀ t, -2 < t → T (t+1) = Real.exp (T t)) ∧
    (∀ t, -2 < t → AnalyticAt ℝ T t ∧ 0 < deriv T t) ∧
    (∀ t, t ≤ -2 → T t = 0) ∧
    (∀ n : ℕ, ∀ t : ℝ, 5 * (n : ℝ) + 1 ≤ t → Real.exp^[n] t < T t) ∧
    TetrationOMinimal T ∧ OMinimal T

end Short.Full
