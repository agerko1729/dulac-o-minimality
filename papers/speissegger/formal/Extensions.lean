module

public import ExtensionsQuestion
public import JointProgression
public import SemialgebraicSections
public import WindowsProof
public import MethodsProof
public import SaddleCheck

/-! # Simultaneous extension of the results in the ancillary archive -/

@[expose] public section
noncomputable section
open DulacOmin
namespace Speissegger.Extensions

/-- Use the specific predicate family of `Methods.common`. Merely
choosing two existential language witnesses would not identify them. -/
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
  have hpoly := AlgebraicSections.polynomial big
  refine ⟨d,P,?_,hpoly,(AlgebraicSections.polynomial_iff_semialgebraic _).mp hpoly,
    Strata.Family.joint U,Windows.verified U⟩
  exact ⟨base,Paper.rays U,Saddle.families big,Extra.families big,
    Puiseux.fixed U,GlobalSections.polynomial big,GlobalSections.families big⟩

theorem verified : Claims :=
  ⟨common,Strata.Family.planar,Strata.Family.spherical,Strata.outgoing,Methods.verified⟩

end Speissegger.Extensions
