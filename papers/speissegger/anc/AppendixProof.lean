module
public import AppendixClaims
public import Speissegger
public import PaperProof
public import LeadingProof
public import RayProof
public import SaddleProof
public import ExtraProof
public import GlobalPolynomial
public import GlobalSmooth
public import BoundProof
public import SquareProof
public import CubicProof
public import LeafProof
public import LeafChartProof
public import LeafGateProof
public import PathProof
public import FixedProof

/-! Reuse the witnesses of Speissegger.main for every additional graph. -/
@[expose] public section
noncomputable section
open DulacOmin
namespace Speissegger.Appendix
set_option autoImplicit false

private theorem joint : Common ∧ Bounds.Claim := by
  obtain ⟨d,hd,hf,hp⟩ := Question.simultaneous
  let U := Question.functions d
  let P := Named.allRelations sourceAtoms
  have small : Question.OMinimal (Question.expansion d) :=
    Question.minimal (Question.interprets hf hp)
  have big : Interprets sourceAtoms (FamilyQuestion.expanded U) :=
    Question.interprets hf (fun _ _ h => h)
  have base : OriginalAt d P :=
    ⟨Question.course_at hd small,hp,Question.minimal big,
      FamilyQuestion.families big,SurfaceQuestion.routes big,OrderQuestion.families big,
      CycleQuestion.families big,TransitionQuestion.consequences U P,LimitQuestion.limits U,
      LimitQuestion.polynomial_limits U,InitialValue.families U,LocalCycles.families big⟩
  have all := GlobalSections.families big
  exact ⟨⟨d,P,base,Paper.rays U,Saddle.families big,Extra.families big,
    Fixed.verified U,GlobalSections.polynomial big,all⟩,Bounds.of_families big all⟩

theorem common : Common := joint.1
theorem bounded : Bounds.Claim := joint.2

theorem verified : Claims :=
  ⟨common,bounded,Paper.leading_log,Leaf.verified,LeafChart.verified,LeafGate.verified,
    PathMatch.verified,Square.verified,Cubic.verified⟩

#print axioms verified

end Speissegger.Appendix
