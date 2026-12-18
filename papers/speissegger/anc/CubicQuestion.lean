module
public import Speissegger.CycleQuestion
public import Speissegger.BoundaryQuestion
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Cubic first hits near the unit circle and the one-vertex polycycle -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Speissegger.Cubic
open Question CycleQuestion
open FamilyQuestion (Segment)
open Boundary (inlet outlet)
set_option autoImplicit false

def normSq (z : Plane) := z.1^2 + z.2^2
def circle : Set Plane := {z | normSq z = 1}
def vertex : Plane := (0,1)

/-- The open Euclidean tube. On pairs of reals the default norm would give a square. -/
def tube (r : ℝ) : Set Plane :=
  {z | 0 < r ∧ ∃ p ∈ circle, normSq (z-p) < r^2}

/-- The second choice produces a singular reference field. -/
def factor (singular : Bool) (ε : ℝ) (z : Plane) :=
  if singular then z.1^2 + (z.2-1)^2 + ε^2 else 1 + normSq z

def field (singular : Bool) (ε : ℝ) (z : Plane) : Plane :=
  factor singular ε z • Boundary.velocity ε z

/-- A separate curve in the same coefficient space that approaches the reference. -/
def perturbation (singular : Bool) (η : ℝ) (z : Plane) : Plane :=
  (factor singular 0 z + if singular then η else 0) • (-z.2,z.1) +
    (η * (1-normSq z)) • z

/-- Duration is positive. The target is avoided at all intermediate times.
The entire closed arc must belong to U. -/
def hit (X : Plane → Plane) (δ : ℝ) (U : Set Plane) (h k : ℝ) : Prop :=
  h ∈ Ioo 0 δ ∧ k ∈ Ioo 0 δ ∧ ∃ T γ,
    Segment X (outlet '' Ioo 0 δ)ᶜ U γ T ∧ γ 0 = inlet h ∧ γ T = outlet k

def angle (ε : ℝ) := Real.log (1+ε+ε^2) / ε^2

/-- No definability is imposed on the confinement U or on the allowed parameters B.
They must contain, respectively, the shrinking tube and a right-hand interval. -/
def firstHits (s : Bool) (δ : ℝ) (B : Set ℝ) (U : ℝ → Set Plane) : Set (Fin 3 → ℝ) :=
  {w | w 0 ∈ B ∧ hit (field s (w 0)) δ (U (w 0)) (w 1) (w 2)}

def Obstruction : Prop :=
  ∀ (L : FirstOrder.Language.{0,0}) [L.Structure ℝ], OMinimal L →
    (univ : Set ℝ).DefinableFun L (fun v : Fin 1 → ℝ => (v 0)^2) →
    ∀ (s : Bool) (δ : ℝ), 0 < δ → ∀ (B : Set ℝ) (U : ℝ → Set Plane),
      (∀ᶠ ε in 𝓝[>] (0:ℝ), ε ∈ B ∧ tube (3*ε) ⊆ U ε) →
      ¬ (univ : Set ℝ).Definable L (firstHits s δ B U)

def Passages : Prop :=
  (∀ s ε, 0 < ε → ∀ δ U h k,
    hit (field s ε) δ U h k ↔ hit (Boundary.velocity ε) δ U h k) ∧
  (∀ s δ ε, 0 < ε → ε < δ → ε < 1 → ∀ U, tube (3*ε) ⊆ U →
    (hit (field s ε) δ U ε (ε^2) ↔ Real.cos (angle ε) = -1)) ∧
  (∀ s δ h, h ∈ Ioo 0 δ → hit (field s 0) δ univ h h) ∧
  (∀ r > (0:ℝ), ∀ᶠ ε in 𝓝[>] (0:ℝ), tube (3*ε) ⊆ tube r)

/-- Coefficients of the two one-parameter families are polynomial.
The isolated orbit is the same set for every positive perturbation parameter. -/
def Approximation : Prop :=
  ∀ s, ∃ a b : ℝ → Data 3, Continuous a ∧ Continuous b ∧ a 0 = b 0 ∧
    (∃ c₀ c₁ c₂ c₃ c₄ c₅ e : Data 3, ∀ t : ℝ,
      a t = c₀ + t • c₁ + t^2 • c₂ + t^3 • c₃ + t^4 • c₄ + t^5 • c₅ ∧
      b t = c₀ + t • e) ∧
    (∀ t, (fun z => plane 3 (a t,z)) = field s t ∧
      (fun z => plane 3 (b t,z)) = perturbation s t) ∧
    ∀ η > (0:ℝ), b η ≠ a 0 ∧ LimitCycle univ (fun z => plane 3 (b η,z)) circle

def Reference : Prop :=
  Periodic (field false 0) circle ∧ vertex ∈ circle ∧ field true 0 vertex = 0 ∧
  ∃ γ : ℝ → Plane, Function.Injective γ ∧ range γ = circle \ {vertex} ∧
    (∀ t, HasDerivAt γ (field true 0 (γ t)) t ∧ field true 0 (γ t) ≠ 0) ∧
    Tendsto γ atTop (𝓝 vertex) ∧ Tendsto γ atBot (𝓝 vertex)

def Claims : Prop := Approximation ∧ Reference ∧ Passages ∧ Obstruction

end Speissegger.Cubic
