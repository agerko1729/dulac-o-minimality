module
public import Speissegger.CycleQuestion

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Speissegger.Bounds
open Question FamilyQuestion
set_option autoImplicit false

variable {A E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def isolated (V : A × E → E) (D : Set (A × E)) (M : Set E) (a : A) : Set (Set E) :=
  {C | CycleQuestion.LimitCycle (M ∩ fibre D a) (fun z => V (a,z)) C}

/-- A single finite bound for the whole family, counting distinct orbits.
    An infinite set has infinite extended cardinality. -/
def Bounded (V : A × E → E) (D : Set (A × E)) (M : Set E) : Prop :=
  ∃ N : ℕ, ∀ a, (isolated V D M a).encard ≤ N

/-- Uniform finiteness of isolated periodic orbits for all globally subanalytic
    families with open phase fibres and C¹ regularity on each fibre. -/
def Claim : Prop :=
  ∀ (A : Type) [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A],
    (∀ (V : A × Plane → Plane) D, Given restrictedField (graph D V) →
      Planar D V → Bounded V D univ) ∧
    (∀ (V : A × Space → Space) D, Given restrictedField (graph D V) →
      Spherical D V → Bounded V D sphere)

end Speissegger.Bounds
