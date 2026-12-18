module

public import Speissegger.Question

@[expose] public section
noncomputable section
open Set Filter Topology Speissegger.Question
namespace Speissegger.Paper
set_option autoImplicit false

/-- Proposition 3.4 uses only the leading estimate. The determination
agrees with the real negative logarithm wherever the data are real. -/
def LeadingLog : Prop :=
  ∀ (G : ℂ → ℂ) (C α c : ℝ), 0 < C → 0 < α → 0 < c →
    DifferentiableOn ℂ G (quadratic C) →
    Tendsto (fun z => G z * Complex.exp ((α:ℂ)*z))
      (comap Complex.re atTop ⊓ 𝓟 (quadratic C)) (𝓝 (c:ℂ)) →
    ∃ D > 0, quadratic D ⊆ quadratic C ∧
    ∃ L : ℂ → ℂ, DifferentiableOn ℂ L (quadratic D) ∧
      (∀ z ∈ quadratic D, Complex.exp (-L z) = G z) ∧
      (∀ x y : ℝ, (x:ℂ) ∈ quadratic D → G (x:ℂ) = (y:ℂ) →
        0 < y ∧ L (x:ℂ) = -(Real.log y:ℂ)) ∧
      (∃ E > 0, quadratic E ⊆ L '' quadratic D) ∧
      ∀ E > 0, ∃ F > 0, quadratic F ⊆ quadratic D ∩ L ⁻¹' quadratic E

end Speissegger.Paper
