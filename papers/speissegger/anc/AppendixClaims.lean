module
public import Speissegger.Challenges
public import PaperClaims
public import LeadingQuestion
public import RayQuestion
public import SaddleQuestion
public import ExtraQuestion
public import GlobalFamilyQuestion
public import BoundQuestion
public import SquareStatement
public import CubicQuestion
public import LeafQuestion
public import LeafChartQuestion
public import LeafGateQuestion
public import PathQuestion
public import FixedQuestion

/-! Closed mathematical assertions for Appendix B. No research proof is imported. -/
@[expose] public section
noncomputable section
open Set
namespace Speissegger.Appendix
open Question
set_option autoImplicit false

/-- The body of the archived Statement, with the two existential
witnesses left free. The equality below is by reduction. -/
def OriginalAt (d : germs → ℝ) (P : Predicates) : Prop :=
  let L := language (functions d) P
  CourseAt d ∧ (∀ k, predicates d k ⊆ P k) ∧ OMinimal L ∧
    FamilyQuestion.Families L ∧ SurfaceQuestion.Routes L ∧ OrderQuestion.Families L ∧
    CycleQuestion.CoefficientFamilies L ∧ TransitionQuestion.Consequences L ∧
    LimitQuestion.Limits L ∧ LimitQuestion.PolynomialLimits L ∧
    InitialValue.Families L ∧ LocalCycles.Families L

theorem original : Statement = (∃ d P, OriginalAt d P) := rfl

/-- Every degree, parameter family and ray uses the original witnesses. -/
def Common : Prop :=
  ∃ d P, let L := language (functions d) P
    OriginalAt d P ∧ Paper.Rays L ∧ Saddle.Families L ∧ Extra.Families L ∧
      Fixed.Claim L ∧ GlobalSections.Polynomial L ∧ GlobalSections.Families L

def Claims : Prop :=
  Common ∧ Bounds.Claim ∧ Paper.LeadingLog ∧ Leaf.Claims ∧ LeafChart.Claims ∧
    LeafGate.Claims ∧ PathMatch.Claim ∧ Square.Claim ∧ Cubic.Claims

theorem to_statement (h : Claims) : Statement := by
  obtain ⟨d,P,hbase,_⟩ := h.1
  exact ⟨d,P,hbase⟩

theorem to_paper (h : Claims) : Paper.Claims :=
  Paper.of_statement (to_statement h)

end Speissegger.Appendix
