module
public import Speissegger.Example.Question
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! # A scalar representative can oscillate at an excluded far end -/

@[expose] public section
noncomputable section
open Set
namespace Speissegger.LeafChart
open Question
open Example (unit square)
set_option autoImplicit false

def changeCoord (t : ℝ) := t + (1/8:ℝ)*t*(1-t)^3 * Real.sin (1/(1-t))
def sides : Set Plane := {0} ×ˢ unit ∪ {1} ×ˢ unit

/-- First inverse-chart column, analytic even at the omitted point. -/
def horizontal (z : Space) : Space :=
  ((1-z.2-z.1.1^2,-z.1.1*z.1.2),z.1.1*(1-z.2))

def inlet (t : ℝ) := liftPoint (0,changeCoord t)
def outlet (t : ℝ) := liftPoint (1,t)

def Claims : Prop :=
  AnalyticOnNhd ℝ changeCoord (Iio 1) ∧ changeCoord 0 = 0 ∧
  StrictMonoOn changeCoord (Ico 0 1) ∧ changeCoord '' unit = unit ∧
  AnalyticField horizontal ∧ (∀ z, planeField horizontal z = (1,0)) ∧
  Adapted horizontal sides {square} ∧ Correspondence changeCoord ∧
  (∀ u ∈ unit, ∀ v ∈ unit,
    next horizontal (gates sides false) (interiors {square}) (inlet u) (outlet v) ↔
      changeCoord u = v) ∧
  ∀ (L : FirstOrder.Language.{0,0}) [L.Structure ℝ], OMinimal L →
    ¬ (univ : Set ℝ).Definable₂ L (graph unit changeCoord)

end Speissegger.LeafChart
