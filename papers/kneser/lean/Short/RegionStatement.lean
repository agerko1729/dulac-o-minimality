import Short.KneserClassical
import Short.TailStatement

/-! Literal local data from the conformal construction. This theorem
constructs the real functions in its conclusion. -/
noncomputable section
open Set
namespace Short.Kneser

def RegionData (L : ℂ) (F : ℂ → ℂ) : Prop :=
  Complex.exp L = L ∧ 0 < L.im ∧ L.im < Real.pi ∧
    let H := {z : ℂ | L.re ≤ z.re ∧ ‖z‖ ≤ ‖L‖ ∧ z ≠ L ∧ z ≠ star L}
    AnalyticOnNhd ℂ F H ∧ InjOn F H ∧ F 1 = 0 ∧
      (∀ x ∈ Icc L.re (Real.exp L.re), (F x).im = 0) ∧
      (∀ z : ℂ, z.re = L.re → ‖z‖ < ‖L‖ → F (Complex.exp z) = F z + 1)

def RegionTheorem : Prop :=
  ∀ (L : ℂ) (F : ℂ → ℂ), RegionData L F →
  ∃ (A T : ℝ → ℝ),
    (∀ x ∈ Icc L.re (Real.exp L.re), F x = A x) ∧
    InitialData A ∧ (∀ x, T (A x) = x) ∧
    (∀ t x, graph t x ↔ -2 < t ∧ T t = x) ∧
    T 0 = 1 ∧ (∀ t, -2 < t → T (t+1) = Real.exp (T t)) ∧
    (∀ t, -2 < t → AnalyticAt ℝ T t ∧ 0 < deriv T t) ∧
    (∀ t, t ≤ -2 → T t = 0) ∧
    (∀ n : ℕ, ∀ t : ℝ, 5 * (n : ℝ) + 1 ≤ t → Real.exp^[n] t < T t) ∧
    TetrationOMinimal T ∧ Full.OMinimal T

end Short.Kneser
