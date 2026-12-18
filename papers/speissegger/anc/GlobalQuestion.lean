module

public import Speissegger.LocalCycles.Question

@[expose] public section
noncomputable section
open Set 
namespace Speissegger.GlobalSections
open Question
open FamilyQuestion (fibre Given Names)
set_option autoImplicit false

open CycleQuestion (compactified Data sectionImage Orbit Detects)

/-- The chart specifies the section coordinates only. The return, the
orbit and its isolation are all tested on the whole sphere. -/
def Spherical (L : FirstOrder.Language) [L.Structure ℝ] (k : ℕ) : Prop :=
  ∃ (m : ℕ) (n : Fin m → Space) (W : Fin m → Set (Data k × Plane)),
    (∀ i, n i ∈ sphere ∧
      Detects L (compactified k) sphere sphere (fromChart (n i))
        (fun a => chartVelocity (n i) (fun z => compactified k (a,z))) (W i) ∧
      LocalCycles.Tests L (compactified k) sphere sphere (fromChart (n i)) (W i)) ∧
    ∀ a C, Orbit sphere (fun z => compactified k (a,z)) C →
      ∃ i, (C ∩ sectionImage (fromChart (n i)) (W i) a).Nonempty

def Polynomial (L : FirstOrder.Language) [L.Structure ℝ] : Prop :=
  ∀ k, LocalCycles.Planar L k ∧ Spherical L k

end Speissegger.GlobalSections
