import Short.UnconditionalStatement
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Kneser's translated cells and normalized uniformization

The region includes the two nonreal edges and omits the two fixed points.
The logarithmic chart is normalized by an upper-sector limit. In particular
no regularity of this chart on the real axis is assumed.
-/

noncomputable section
open Set Complex Filter
open scoped Topology
namespace Short.Kneser.History
set_option autoImplicit false

def upper : Set ℂ := {z | 0 < z.im}

def region (L : ℂ) : Set ℂ :=
  {z | L.re ≤ z.re ∧ ‖z‖ ≤ ‖L‖ ∧ z ≠ L ∧ z ≠ star L} ∩ upper

structure Linearizes (L : ℂ) (χ : ℂ → ℂ) : Prop where
  analytic : AnalyticOnNhd ℂ χ upper
  zero : χ L = 0
  normalized : HasDerivAt χ 1 L
  equation : ∀ z ∈ upper, L * χ (log z) = χ z

structure Branch (L : ℂ) (χ ψ : ℂ → ℂ) : Prop where
  analytic : AnalyticOnNhd ℂ ψ (region L)
  value : ∀ z ∈ region L, exp (ψ z) = χ z
  normalized : Tendsto (fun z => ψ z - log (z-L)) (𝓝[region L] L) (𝓝 0)

def cells (L : ℂ) (ψ : ℂ → ℂ) : Set ℂ :=
  {w | ∃ z ∈ region L, ∃ k : ℤ, ψ z + k*L = w}

/-- Values of the analytically continued upper branch on the two real sides. -/
def RealSides (L : ℂ) (ψ : ℂ → ℂ) (τ : ℝ → ℂ) : Prop :=
  ∀ x ∈ Icc L.re (Real.exp L.re), x ≠ 1 →
    ∃ f : ℂ → ℂ, AnalyticAt ℂ f x ∧ f x = τ x ∧ ψ =ᶠ[𝓝[region L] (x:ℂ)] f

def fullCells (L : ℂ) (ψ : ℂ → ℂ) (τ : ℝ → ℂ) : Set ℂ :=
  cells L ψ ∪ {w | ∃ x ∈ Icc L.re (Real.exp L.re), x ≠ 1 ∧ ∃ k : ℤ, τ x + k*L = w}

structure Uniformizer (L : ℂ) (ψ ρ : ℂ → ℂ) : Prop where
  analytic : AnalyticOnNhd ℂ ρ (cells L ψ)
  bijective : BijOn ρ (cells L ψ) upper
  shift : ∀ w ∈ cells L ψ, ρ (w+L) = ρ w + 1

/-- Boundary values on the entire real segment, including 1, extended by
the Abel equation on the real line. -/
def Continues (L : ℂ) (ψ ρ : ℂ → ℂ) (Ψ : ℝ → ℝ) : Prop :=
  (∀ x, Ψ (Real.exp x) = Ψ x + 1) ∧
  ∀ x ∈ Icc L.re (Real.exp L.re),
    Tendsto (fun z => ρ (ψ z)) (𝓝[region L] (x:ℂ)) (𝓝 (Ψ x : ℂ))

/-- The functions at the first two stages exist. Every solution to those
two specifications gives an open domain with a conformal uniformizer, and
every such uniformizer gives the geometric function up to real translation. -/
def Identification : Prop :=
  ∃ (L : ℂ) (F : ℂ → ℂ) (A : ℝ → ℝ),
    RegionData L F ∧ Spec A ∧
    (∀ x ∈ Icc L.re (Real.exp L.re), F x = A x) ∧
    (∀ d : ℝ, Tendsto (fun x => A x + d) atBot (𝓝 0) ↔ d = 2) ∧
    (∀ t : ℝ, -2 < t → T t = Function.invFun (fun x => A x + 2) (t+2)) ∧
    (∃ χ, Linearizes L χ) ∧ ∀ χ, Linearizes L χ →
      (∀ z ∈ upper, Tendsto (fun n => L^n * (log^[n] z-L)) atTop (𝓝 (χ z))) ∧
      (∃ ψ, Branch L χ ψ) ∧ ∀ ψ, Branch L χ ψ →
        IsOpen (cells L ψ) ∧ (∃ τ, RealSides L ψ τ) ∧
        (∀ τ, RealSides L ψ τ → interior (fullCells L ψ τ) = cells L ψ) ∧
        (∃ ρ, Uniformizer L ψ ρ ∧ Continues L ψ ρ (fun x => A x + 2)) ∧
        ∀ ρ, Uniformizer L ψ ρ → ∃ d : ℝ,
          (∀ z ∈ region L, ρ (ψ z) = F z + d) ∧
          (∀ Ψ, Continues L ψ ρ Ψ ↔ Ψ = (fun x => A x + d))

end Short.Kneser.History
