module
public import MethodsClaims
public import AppendixProof
public import PuiseuxField
public import PuiseuxSteps
public import PuiseuxStandalone
public import AlgebraicProof
public import StrataProof

/-! Reuse the language and interpretation of the simultaneous theorem. -/
@[expose] public section
noncomputable section
open DulacOmin
namespace Speissegger.Methods
set_option autoImplicit false

theorem common : Common := by
  obtain ⟨d,hd,hf,hp⟩ := Question.simultaneous
  let U := Question.functions d
  let P := Named.allRelations sourceAtoms
  have small : Question.OMinimal (Question.expansion d) :=
    Question.minimal (Question.interprets hf hp)
  have big : Interprets sourceAtoms (FamilyQuestion.expanded U) :=
    Question.interprets hf (fun _ _ h => h)
  have base : Appendix.OriginalAt d P :=
    ⟨Question.course_at hd small,hp,Question.minimal big,
      FamilyQuestion.families big,SurfaceQuestion.routes big,OrderQuestion.families big,
      CycleQuestion.families big,TransitionQuestion.consequences U P,LimitQuestion.limits U,
      LimitQuestion.polynomial_limits U,InitialValue.families U,LocalCycles.families big⟩
  refine ⟨d,P,?_,AlgebraicSections.polynomial big⟩
  exact ⟨base,Paper.rays U,Saddle.families big,Extra.families big,
    Puiseux.fixed U,GlobalSections.polynomial big,GlobalSections.families big⟩

theorem verified : Claims :=
  ⟨common,Puiseux.arithmetic,Puiseux.steps,Puiseux.reduction,Strata.verified,Appendix.verified⟩

#print axioms verified

end Speissegger.Methods
