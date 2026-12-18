import Short.FullStatement
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! A geometric definition of a graph by unique specification. The
isolation of this module permits inspection without the proof library.
Nonemptiness of the graph is the independent complex existence problem. -/
noncomputable section
open Set Function Filter
open scoped Topology
namespace Short.Kneser

def Spec (A : ℝ → ℝ) : Prop :=
  (∀ x, AnalyticAt ℝ A x) ∧ A 1 = 0 ∧ (∀ x, A (Real.exp x) = A x + 1) ∧
  ∃ (a : ℝ) (F : ℂ → ℂ),
    0 < a ∧ a < 1 ∧ Real.exp a * Real.cos (Real.sqrt ((Real.exp a)^2 - a^2)) = a ∧
    let H := {z : ℂ | a ≤ z.re ∧ ‖z‖ < Real.exp a}
    AnalyticOnNhd ℂ F H ∧
      (∀ z ∈ H, z.re = a → ∀ᶠ w in 𝓝 z, F (Complex.exp w) = F w + 1) ∧
      Bijective (fun p : H × ℤ => F p.1 + p.2) ∧ ∀ x : ℝ, F x = A x

/-- The inverse graph determined by the fundamental-region description. -/
def graph (t x : ℝ) : Prop := ∃ A, Spec A ∧ A x = t

/-- The domain clause makes the role of existence explicit. -/
def GraphTheorem : Prop :=
  GraphOMinimal graph ∧
    (∀ t, (∃ x, graph t x) ↔ -2 < t ∧ ∃ A, Spec A) ∧
    (∀ A, Spec A → ∀ t x, graph t x ↔ A x = t) ∧
    (∀ A B, Spec A → Spec B → A = B)

end Short.Kneser
