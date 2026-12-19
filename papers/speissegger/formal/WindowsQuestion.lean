module
public import Speissegger.InitialValue.Question

/-!
# A joint analytic equation for endpoints

The phase region and the graph of the equation each use one relation
for the whole family. Openness and analyticity concern only the phase
and endpoint coordinates. No continuity in the parameter is required.
-/

@[expose] public section
noncomputable section
open Set
namespace Speissegger.Windows
open Question FamilyQuestion InitialValue

/-- The equation describes all passages in the smaller region, in either
orientation. On its open domain it also detects passages in the original
phase domain. Its derivative in the last ordinate is one. -/
def Equation (L : FirstOrder.Language) [L.Structure ℝ]
    {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (D E : Set (A × Plane)) (f : A × Plane → ℝ) : Prop :=
  ∃ (W : Set (A × Plane × Plane)) (g : A × Plane × Plane → ℝ),
    Names L W ∧ Names L (graph W g) ∧
    (∀ a, IsOpen (fibre W a) ∧ AnalyticOnNhd ℝ (fun p => g (a,p)) (fibre W a)) ∧
    (∀ a x y, (a,x,y) ∈ W → HasDerivAt (fun t => g (a,x,y.1,t)) 1 y.2) ∧
    endpoints E f = {p ∈ W | g p = 0} ∧
    W ∩ endpoints D f = endpoints E f

/-- One definable phase region covers the domain up to a thin set.
One regular equation works on that region for all parameters. -/
def Families (L : FirstOrder.Language) [L.Structure ℝ] : Prop :=
  ∀ (A : Type) [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    (f : A × Plane → ℝ) D, Given restrictedField (graph D f) → Regular D f →
      ∃ E ⊆ D, Names L E ∧ Names L (D \ E) ∧
        (∀ a, IsOpen (fibre E a) ∧ interior (fibre (D \ E) a) = ∅ ∧
          AnalyticOnNhd ℝ (fun z => f (a,z)) (fibre E a)) ∧
        Equation L D E f

end Speissegger.Windows
