module
public import Speissegger.FamilyQuestion

@[expose] public section
noncomputable section
open Set Filter Speissegger.Question Speissegger.FamilyQuestion
namespace Speissegger.Paper
set_option autoImplicit false

/-- The power region of Theorem 3.1. -/
def powerRegion (D : ℝ) (k : ℕ) :=
  {z : ℂ | D < z.re ∧ D * ‖z‖^k < z.re^(k+1)}

/-- Coefficients can be complex or zero. Thresholds depend on the truncation. -/
def Rays (L : FirstOrder.Language) [L.Structure ℝ] :=
  ∀ (D : ℝ) (k : ℕ) (G : ℂ → ℂ) (a : ℕ → ℝ) (P : ℕ → Polynomial ℂ),
    0 < D → 1 ≤ k → 0 < a 0 → StrictMono a → Tendsto a atTop atTop →
    DifferentiableOn ℂ G (powerRegion D k) →
    (∀ j : ℕ, ∃ R : ℝ, ∀ z ∈ powerRegion D k, R ≤ z.re →
      ‖G z - ∑ u ∈ Finset.range (j+1), (P u).eval z * Complex.exp ((-a u : ℝ)*z)‖
        ≤ Real.exp (-a j * z.re)) →
    (∀ g : ℝ → ℝ, (∀ᶠ t : ℝ in atTop, G t = (g t:ℂ)) →
      ∃ b : ℝ, 0 ≤ b ∧ Names L (graph (Ioi b) g)) ∧
    (∀ f : ℝ → ℝ, (∀ᶠ t : ℝ in atTop, G t = (f (Real.exp (-t)):ℂ)) →
      ∃ b > (0:ℝ), Names L (graph (Ioo 0 b) f))

end Speissegger.Paper
