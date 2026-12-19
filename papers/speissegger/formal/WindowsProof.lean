module
public import WindowsPhase
public import WindowsResidual
public import Speissegger.COne.Compatible
public import Speissegger.InitialValue

/-!
# Finite local equations as a consequence of joint endpoint definability

This proves the conclusion of the finite local equations proposition
using the initial-value theorem. It does not require a definable choice
of the auxiliary values in the proof of that theorem.
-/

@[expose] public section
noncomputable section
open Set DulacOmin
namespace Speissegger.Windows
open FamilyQuestion

theorem verified (U : Set (ℝ → ℝ)) : Families (expanded U) := by
  intro A _ _ _ f D hf hr
  have hm : DefMap sourceAtoms D f := hf.global.definable
  have hs : Subanalytic.Respects (D.indicator f) :=
    (COne.global_indicator COne.Projects.real hf.global).1
  obtain ⟨E,he,hE,h⟩ := phase hs hm.domain (fun a => (hr a).1)
  have hd := endpoints_restrict hr he (InitialValue.endpoint_graph hf hr) hE
  exact ⟨E,he,names hE,names (hm.domain.inter hE.compl),h,
    residual hr he (fun a => (h a).1) (fun a => (h a).2.2) hd U⟩

end Speissegger.Windows
