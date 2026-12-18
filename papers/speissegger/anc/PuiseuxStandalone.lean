module
public import PuiseuxStandaloneQuestion
public import PuiseuxFixed
public import Speissegger.Answer.Language

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Speissegger.Puiseux
set_option autoImplicit false

open DulacOmin

/-- This proof can be checked separately from general-family coverage. -/
theorem standalone : Standalone := by
  have h : Interprets sourceAtoms (FamilyQuestion.expanded ∅) :=
    Question.interprets (by simp) (fun _ _ h => h)
  exact ⟨Named.allRelations sourceAtoms,Question.minimal h,fixed ∅⟩

end Speissegger.Puiseux
