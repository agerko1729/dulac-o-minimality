module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.RCLike.Sqrt
public import Mathlib.ModelTheory.Definability

/-! # Speissegger's two 2022 questions in Cartesian coordinates

All the definitions used in the conclusion are in this file or Mathlib.
An analytic tangent field on the sphere extends to an analytic function
near the sphere by radial projection. A regular end is reached in finite
time. Thus we use ordinary integral curves on compact time intervals.
-/

@[expose] public section
noncomputable section
open Set Filter Topology FirstOrder.Language.Structure
namespace Speissegger.Plain
set_option autoImplicit false

def RealExpansion (L : FirstOrder.Language) [L.Structure ℝ] : Prop :=
  (∀ c : ℝ, ∃ a : L.Functions 0, ∀ x, funMap a x = c) ∧
  (∃ a : L.Functions 2, ∀ x : Fin 2 → ℝ, funMap a x = x 0 + x 1) ∧
  (∃ a : L.Functions 2, ∀ x : Fin 2 → ℝ, funMap a x = x 0 * x 1) ∧
  (∃ a : L.Functions 1, ∀ x : Fin 1 → ℝ, funMap a x = -x 0) ∧
  (∃ a : L.Relations 2, ∀ x : Fin 2 → ℝ, RelMap a x ↔ x 0 < x 1) ∧
  (∃ a : L.Functions 1, ∀ x : Fin 1 → ℝ, funMap a x = Real.exp (x 0)) ∧
  ∀ n (a b : Fin n → ℝ) (f : (Fin n → ℝ) → ℝ), AnalyticOnNhd ℝ f (Icc a b) →
    ∃ s : L.Functions n, ∀ x, funMap s x = (Icc a b).indicator f x

def OMinimal (L : FirstOrder.Language) [L.Structure ℝ] : Prop :=
  ∀ A S : Set ℝ, A.Definable₁ L S → ∃ n, ∃ I : Fin n → Set ℝ, S = (⋃ i, I i) ∧
    ∀ i, (∃ x, I i = {x}) ∨ (∃ a b, I i = Ioo a b) ∨
      (∃ b, I i = Iio b) ∨ (∃ a, I i = Ioi a) ∨ I i = univ

def Germ (L : FirstOrder.Language) [L.Structure ℝ] (f : ℝ → ℝ) : Prop :=
  ∃ ε > 0, (univ : Set ℝ).Definable L {v : Fin 2 → ℝ | v 0 ∈ Ioo 0 ε ∧ f (v 0) = v 1}

abbrev Point := (ℝ × ℝ) × ℝ
def dot (x y : Point) : ℝ := x.1.1 * y.1.1 + x.1.2 * y.1.2 + x.2 * y.2
def sphere : Set Point := {x | dot x x = 1}

def Defined (L : FirstOrder.Language) [L.Structure ℝ] (S : Set Point) : Prop :=
  (univ : Set ℝ).Definable L {v : Fin 3 → ℝ | ((v 0, v 1), v 2) ∈ S}

/-- W is the union of the transverse cells. The open arc stays in one member of C. -/
def Next (X : Point → Point) (W : Set Point) (C : Set (Set Point)) (p q : Point) : Prop :=
  p ∈ W ∧ q ∈ W ∧ p ≠ q ∧ ∃ H ∈ C, ∃ T > 0, ∃ γ : ℝ → Point, γ 0 = p ∧ γ T = q ∧
    (∀ t ∈ Icc 0 T, γ t ∈ sphere ∧ X (γ t) ≠ 0 ∧ HasDerivAt γ (X (γ t)) t) ∧
    ∀ t ∈ Ioo 0 T, γ t ∈ H

def Correspondences (L : FirstOrder.Language) [L.Structure ℝ] : Prop :=
  ∀ X : Point → Point, AnalyticOnNhd ℝ X sphere → (∀ p ∈ sphere, dot p (X p) = 0) →
    (univ : Set ℝ).Definable L {v : Fin 6 → ℝ |
      ((v 0, v 1), v 2) ∈ sphere ∧ X ((v 0, v 1), v 2) = ((v 3, v 4), v 5)} ∧
    ∀ (W : Set Point) (C : Set (Set Point)), Defined L W → W ⊆ sphere → C.Finite →
    (∀ H ∈ C, Defined L H ∧ H ⊆ sphere ∧ Disjoint W H ∧
      (Nonempty ((ℝ × ℝ) ≃ₜ H) ∨ Nonempty (ℝ ≃ₜ H))) →
    (univ : Set ℝ).Definable L
      {v : Fin 6 → ℝ | Next X W C ((v 0, v 1), v 2) ((v 3, v 4), v 5)} ∧
    (∀ p q r, Next X W C p q → Next X W C p r → q = r) ∧
    ∀ (ξ η : ℝ → Point) (f : ℝ → ℝ) (b : ℝ), AnalyticAt ℝ ξ 0 → AnalyticAt ℝ η 0 →
      0 < b → InjOn η (Ioo 0 b) → Tendsto f (𝓝[>] 0) (𝓝[>] 0) →
      (∀ᶠ r in 𝓝[>] (0:ℝ), Next X W C (ξ r) (η (f r))) → Germ L f

/-- The complex estimates suffice even without an image hypothesis on the logarithm. -/
def DulacGerms (L : FirstOrder.Language) [L.Structure ℝ] : Prop :=
  ∀ (f : ℝ → ℝ) (G : ℂ → ℂ) (a : ℕ → ℝ) (P : ℕ → Polynomial ℝ) (c C : ℝ),
    0 < a 0 → StrictMono a → Tendsto a atTop atTop → 0 < c → P 0 = Polynomial.C c →
    0 < C →
    let Ω := (fun z : ℂ => z + C * Complex.sqrt (1 + z)) '' {z | 0 < z.re}
    DifferentiableOn ℂ G Ω → (∀ᶠ t : ℝ in atTop, G t = (f (Real.exp (-t)) : ℂ)) →
    (∀ (n : ℕ) (ε : ℝ), 0 < ε → ∃ R : ℝ, ∀ z ∈ Ω, R ≤ z.re →
      ‖G z - ∑ j ∈ Finset.range (n+1), (P j).eval₂ (algebraMap ℝ ℂ) z *
        Complex.exp ((-a j : ℝ) * z)‖ ≤ ε * Real.exp (-a n * z.re)) → Germ L f

/-- Choose one language and interpretation before any fields, cells or germs. -/
def TwoConjectures : Prop :=
  ∃ (L : FirstOrder.Language.{0,0}) (i : L.Structure ℝ),
    letI := i
    RealExpansion L ∧ OMinimal L ∧ Correspondences L ∧ DulacGerms L

end Speissegger.Plain
