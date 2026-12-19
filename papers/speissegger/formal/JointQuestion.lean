module

public import UniformQuestion

/-! # Joint progression on the sphere -/

@[expose] public section
noncomputable section
open Set
namespace Speissegger
open Question
open FamilyQuestion (fibre Given Names restrictedField)

namespace Strata.Family

def start (X : Space → Space) (K : Set (Set Plane)) (g : Set Plane → Bool) :=
  gates (⋃₀ selected (planeField X) K g true) (decide (X omitted ≠ 0))

def through (X : Space → Space) (K : Set (Set Plane)) (g : Set Plane → Bool) :=
  interiors (selected (planeField X) K g false)

/-- Both graphs assign the off-sphere default afresh at every input. -/
def progress {A : Type} {m : ℕ} (X : A × Space → Space)
    (W : Fin m → Set (A × Plane)) (g : A → Set Plane → Bool) (backward : Bool) :
    Set ((A × Space) × Space) :=
  {p | let a := p.1.1
       let v := fun z => X (a,z)
       (p.1.2,p.2) ∈ (if backward then backwardGraph else forwardGraph)
         v (start v (cells W a) (g a)) (through v (cells W a) (g a))}

/-- The graph on the sphere is globally subanalytic. Smoothness is
required in the phase variables alone. The chosen planar cells and flags
are jointly globally subanalytic. Progression is named in the expansion. -/
def Joint (L : FirstOrder.Language) [L.Structure ℝ] : Prop :=
  ∀ (A : Type) [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    (X : A × Space → Space), Given restrictedField (graph (univ ×ˢ sphere) X) →
    FamilyQuestion.Spherical (univ ×ˢ sphere) X →
    ∃ (m : ℕ) (W : Fin m → Set (A × Plane)) (g : A → Set Plane → Bool),
      Uniform restrictedField (fun p => planeField (fun z => X (p.1,z)) p.2) W g ∧
      (∀ a, let v := fun z => X (a,z)
        Spherical v (cells W a) (g a) ∧
        start v (cells W a) (g a) ∪ ⋃₀ through v (cells W a) (g a) =
          {p ∈ sphere | v p ≠ 0} ∧ Outgoing v (cells W a) (g a)) ∧
      ∀ b, Names L (progress X W g b) ∧ ∀ a x, ∃! y, ((a,x),y) ∈ progress X W g b

end Strata.Family

end Speissegger
