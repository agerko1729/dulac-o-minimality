module
public import FixedQuestion

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Speissegger.Puiseux
set_option autoImplicit false

/-- One o-minimal expansion supplies exact endpoint equations in all
fixed compact analytic rectangles. -/
def Standalone : Prop := ∃ P : Question.Predicates,
  Question.OMinimal (Question.language ∅ P) ∧ Fixed.Claim (Question.language ∅ P)

end Speissegger.Puiseux
