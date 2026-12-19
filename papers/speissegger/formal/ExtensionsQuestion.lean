module

public import MethodsClaims
public import JointQuestion
public import SemialgebraicSectionsQuestion
public import WindowsQuestion

/-! # Joint progression and semialgebraic sections in the same expansion -/

@[expose] public section
noncomputable section
open Set
namespace Speissegger
open Question

namespace Extensions

def Common : Prop :=
  ∃ d P, let L := language (functions d) P
    Methods.OldAt d P ∧ AlgebraicSections.Polynomial L ∧
      AlgebraicSections.SemialgebraicPolynomial L ∧ Strata.Family.Joint L ∧ Windows.Families L

def Claims : Prop :=
  Common ∧ Strata.Family.PlanarClaims ∧ Strata.Family.SphereClaims ∧
    Strata.OutgoingClaims ∧ Methods.Claims

end Extensions
end Speissegger
