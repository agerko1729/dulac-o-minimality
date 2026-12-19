module

public import AlgebraicQuestion
public import SemialgebraicQuestion

/-!
# Jointly semialgebraic sections

Only the section sets must be semialgebraic. Return and isolation tests
may use the expansion `L`. In the spherical assertion both the ambient
phase space and the allowed trajectory domain are the full sphere.
-/

@[expose] public section
noncomputable section

namespace Speissegger.AlgebraicSections
open Set Question
open FamilyQuestion (fibre)
open CycleQuestion (Data Orbit sectionImage Detects plane compactified)
set_option autoImplicit false

def SemialgebraicPlanar (L : FirstOrder.Language) [L.Structure ℝ] (k : ℕ) : Prop :=
  ∃ (m : ℕ) (W : Fin m → Set (Data k × Plane)),
    (∀ i, Orders.Semialgebraic (W i) ∧
      Detects L (plane k) univ univ id (fun a z => plane k (a,z)) (W i) ∧
      LocalCycles.Tests L (plane k) univ univ id (W i)) ∧
    ∀ a C, Orbit univ (fun z => plane k (a,z)) C → ∃ i, (C ∩ fibre (W i) a).Nonempty

def SemialgebraicSpherical (L : FirstOrder.Language) [L.Structure ℝ] (k : ℕ) : Prop :=
  ∃ (m : ℕ) (n : Fin m → Space) (W : Fin m → Set (Data k × Plane)),
    (∀ i, n i ∈ sphere ∧ Orders.Semialgebraic (W i) ∧
      Detects L (compactified k) sphere sphere (fromChart (n i))
        (fun a => chartVelocity (n i) (fun z => compactified k (a,z))) (W i) ∧
      LocalCycles.Tests L (compactified k) sphere sphere (fromChart (n i)) (W i)) ∧
    ∀ a C, Orbit sphere (fun z => compactified k (a,z)) C →
      ∃ i, (C ∩ sectionImage (fromChart (n i)) (W i) a).Nonempty

def SemialgebraicPolynomial (L : FirstOrder.Language) [L.Structure ℝ] : Prop :=
  ∀ k, SemialgebraicPlanar L k ∧ SemialgebraicSpherical L k

end Speissegger.AlgebraicSections
