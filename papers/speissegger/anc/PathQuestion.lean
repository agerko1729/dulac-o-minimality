module
public import Speissegger.CycleQuestion

@[expose] public section
noncomputable section
open Set Topology
namespace Speissegger.PathMatch
set_option autoImplicit false

abbrev unit : Set ℝ := Icc 0 1

/-- There is an oriented homeomorphism whose uniform error is strictly
less than the threshold. The reparametrization need not be definable. -/
def Uniform {E : Type} (d : E → E → ℝ) (γ η : ℝ → E) (T e : ℝ) :=
  ∃ h : unit ≃ₜ Icc (0:ℝ) T, StrictMono h ∧ ∃ c < e, ∀ t : unit, d (η (h t)) (γ t) ≤ c

def Claim : Prop :=
  ∀ (E : Type) [TopologicalSpace E] (d : E → E → ℝ) (γ η : ℝ → E) (T e : ℝ),
    0 < T → Continuous (Function.uncurry d) →
    ContinuousOn γ unit → ContinuousOn η (Icc 0 T) →
    (CycleQuestion.follows d γ η T e ↔ Uniform d γ η T e)

end Speissegger.PathMatch
