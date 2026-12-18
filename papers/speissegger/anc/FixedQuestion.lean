module
public import Speissegger.InitialValue.Question

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Speissegger.Fixed
open Question FamilyQuestion
set_option autoImplicit false

/-- The nonsingular horizontal region inside the closed rectangle. -/
def region (a b : Plane) (V : Plane → Plane) : Set Plane :=
  (Ioo a.1 b.1 ×ˢ Ioo a.2 b.2) ∩ {p | (V p).1 ≠ 0}

def slope (V : Plane → Plane) (p : Plane) : ℝ := (V p).2 / (V p).1

/-- A single analytic equation on an open domain describes all endpoint
pairs in either order. Its last partial derivative is identically one. -/
def Equation (L : FirstOrder.Language) [L.Structure ℝ] (D : Set Plane)
    (f : Plane → ℝ) : Prop :=
  IsOpen D ∧ Names L D ∧ ∃ (W : Set (Plane × Plane)) (g : Plane × Plane → ℝ),
    IsOpen W ∧ Names L W ∧ Names L (graph W g) ∧ AnalyticOnNhd ℝ g W ∧
    (∀ p ∈ W, HasDerivAt (fun y => g (p.1,(p.2.1,y))) 1 p.2.2) ∧
    ∀ x y, InitialValue.Reaches D f x y ↔ (x,y) ∈ W ∧ g (x,y) = 0

def Claim (L : FirstOrder.Language) [L.Structure ℝ] : Prop :=
  ∀ (a b : Plane) (V : Plane → Plane),
    AnalyticOnNhd ℝ V (Icc a.1 b.1 ×ˢ Icc a.2 b.2) →
      Equation L (region a b V) (slope V)

end Speissegger.Fixed
