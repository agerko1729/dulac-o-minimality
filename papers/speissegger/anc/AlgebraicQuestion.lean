module

public import OrdersQuestion
public import GlobalQuestion

@[expose] public section
noncomputable section
open Set 
namespace Speissegger.AlgebraicSections
open Question
open FamilyQuestion (fibre Given Names)
set_option autoImplicit false

open CycleQuestion (Data Orbit sectionImage Detects plane compactified)

/-- Ordered-field definability with real parameters holds jointly in the
coefficient tuple and the planar section coordinates. -/
def Planar (L : FirstOrder.Language) [L.Structure ℝ] (k : ℕ) : Prop :=
  ∃ (m : ℕ) (W : Fin m → Set (Data k × Plane)),
    (∀ i, Orders.Defined Orders.pure (W i) ∧
      Detects L (plane k) univ univ id (fun a z => plane k (a,z)) (W i) ∧
      LocalCycles.Tests L (plane k) univ univ id (W i)) ∧
    ∀ a C, Orbit univ (fun z => plane k (a,z)) C → ∃ i, (C ∩ fibre (W i) a).Nonempty

/-- Only the section is in chart coordinates. Both the phase surface
and the allowed trajectory domain for a first return are the sphere. -/
def Spherical (L : FirstOrder.Language) [L.Structure ℝ] (k : ℕ) : Prop :=
  ∃ (m : ℕ) (n : Fin m → Space) (W : Fin m → Set (Data k × Plane)),
    (∀ i, n i ∈ sphere ∧ Orders.Defined Orders.pure (W i) ∧
      Detects L (compactified k) sphere sphere (fromChart (n i))
        (fun a => chartVelocity (n i) (fun z => compactified k (a,z))) (W i) ∧
      LocalCycles.Tests L (compactified k) sphere sphere (fromChart (n i)) (W i)) ∧
    ∀ a C, Orbit sphere (fun z => compactified k (a,z)) C →
      ∃ i, (C ∩ sectionImage (fromChart (n i)) (W i) a).Nonempty

def Polynomial (L : FirstOrder.Language) [L.Structure ℝ] : Prop :=
  ∀ k, Planar L k ∧ Spherical L k

end Speissegger.AlgebraicSections
