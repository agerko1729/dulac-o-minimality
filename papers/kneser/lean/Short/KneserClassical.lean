import Short.KneserSpec

/-! The exact complex-analytic input used from the classical construction.
H includes both edges and excludes the conjugate vertices. The predicate
imposes no condition on translations of the image. -/
noncomputable section
open Set
namespace Short.Kneser

def InitialData (A : ℝ → ℝ) : Prop :=
  (∀ x, AnalyticAt ℝ A x) ∧ A 1 = 0 ∧ (∀ x, A (Real.exp x) = A x + 1) ∧
  ∃ (L : ℂ) (F : ℂ → ℂ),
    Complex.exp L = L ∧ 0 < L.im ∧ L.im < Real.pi ∧
    let H := {z : ℂ | L.re ≤ z.re ∧ ‖z‖ ≤ ‖L‖ ∧ z ≠ L ∧ z ≠ star L}
    AnalyticOnNhd ℂ F H ∧ Set.InjOn F H ∧ ∀ x : ℝ, F x = A x

def ClassicalTheorem : Prop :=
  (∀ A, InitialData A ↔ Spec A) ∧
  ∀ A T : ℝ → ℝ, InitialData A → (∀ x, T (A x) = x) →
    (∀ t x, graph t x ↔ -2 < t ∧ T t = x) ∧
    TetrationOMinimal T ∧ Full.OMinimal T

end Short.Kneser
