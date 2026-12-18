module
public import AppendixClaims
public import PuiseuxDescentQuestion
public import PuiseuxStandaloneQuestion
public import AlgebraicQuestion
public import StrataQuestion

/-! The class of section sets is specified independently of the
o-minimal expansion interpreting the return graphs. -/
@[expose] public section
noncomputable section
open Set
namespace Speissegger.Methods
open Question
set_option autoImplicit false

def OldAt (d : germs → ℝ) (P : Predicates) : Prop :=
  let L := language (functions d) P
  Appendix.OriginalAt d P ∧ Paper.Rays L ∧ Saddle.Families L ∧ Extra.Families L ∧
    Fixed.Claim L ∧ GlobalSections.Polynomial L ∧ GlobalSections.Families L

theorem original : Appendix.Common = (∃ d P, OldAt d P) := rfl

def Common : Prop :=
  ∃ d P, OldAt d P ∧ AlgebraicSections.Polynomial (language (functions d) P)

def Claims : Prop :=
  Common ∧ Puiseux.Arithmetic ∧ Puiseux.Steps ∧ Puiseux.Reduction ∧
    Strata.Claims ∧ Appendix.Claims

theorem to_common (h : Common) : Appendix.Common := by
  obtain ⟨d,P,h,_⟩ := h
  exact ⟨d,P,h⟩

theorem to_appendix (h : Claims) : Appendix.Claims := by
  obtain ⟨hh,_,_,_,_,ha⟩ := h
  exact ⟨to_common hh,ha.2⟩

theorem to_paper (h : Claims) : Paper.Claims :=
  Appendix.to_paper (to_appendix h)

end Speissegger.Methods
