module
public import PuiseuxQuestion
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Speissegger.Puiseux
set_option autoImplicit false

/-- A nonzero germ admits a conventional Laurent–Puiseux representation.
The total reciprocal uses 0⁻¹ = 0. -/
def Arithmetic : Prop :=
  (∀ b, Germ b → (∀ᶠ t in 𝓝[>] (0:ℝ), b t = 0) ∨
    ∃ (s : ℚ) (m : ℕ) (F : ℝ → ℝ), 0 < m ∧ AnalyticAt ℝ F 0 ∧ F 0 ≠ 0 ∧
      ∀ᶠ t in 𝓝[>] (0:ℝ), b t = H s t * F (H (1/m) t)) ∧
  (∀ b c, Germ b → Germ c → Germ (fun t => b t+c t) ∧ Germ (fun t => b t*c t) ∧
    Germ (fun t => (b t)⁻¹) ∧ Germ (euler b)) ∧
  ∀ (n : ℕ) (b : Fin n → ℝ → ℝ) (v : Fin n → ℝ) (F : (Fin n → ℝ) → ℝ),
    (∀ i, Germ (b i)) → (∀ i, Tendsto (b i) (𝓝[>] 0) (𝓝 (v i))) →
    AnalyticAt ℝ F v → Conv (fun t => F (fun i => b i t)) (F v)

def OrderAt {X : Type} (l : Filter X) (x y : X → ℝ) (v : ℝ) (a : X → ℝ)
    (s : ℚ) (d : ℕ) : Prop :=
  ∃ f, Kernel l x y v (fun z => a z/H s (x z)) f ∧
    (∀ i < d, iteratedDeriv i f v = 0) ∧ iteratedDeriv d f v ≠ 0

def measure (s : ℚ) (d : ℕ) := 2*d + if s < 0 then 1 else 0

/-- The same blow-up simultaneously gives strict descent for a
denominator and lexicographic descent for a differentiated state. -/
def Steps : Prop :=
  ∀ (X : Type) (l : Filter X) [NeBot l] (x y a : X → ℝ) (v : ℝ) (s : ℚ) (d : ℕ),
    Tendsto x l (𝓝[>] 0) → Tendsto y l (𝓝 v) → Comparable l x y →
    OrderAt l x y v a s d → 0 < d →
    ∃ (b : ℝ → ℝ) (γ : ℚ) (u : ℝ), Conv b v ∧ 0 < γ ∧ u ≠ 0 ∧
      let w := affine x y b γ
      Tendsto w l (𝓝 u) ∧ Comparable l x w ∧
      (∃ t j, OrderAt l x w u a t j ∧ j < d) ∧
      (2 ≤ d → ∃ t j, OrderAt l x w u (drift x y a b γ) t j ∧
        (j < d ∨ (j = d ∧ d = 2 ∧ s = -γ ∧ t = 0)) ∧ measure t j < measure s d)

end Speissegger.Puiseux
