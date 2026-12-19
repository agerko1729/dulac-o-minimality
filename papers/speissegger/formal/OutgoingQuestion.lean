module

public import StrataQuestion

/-! # The cell entered by the forward leaf at a regular point -/

@[expose] public section
noncomputable section
open Set Topology
namespace Speissegger.Strata
open Question
set_option autoImplicit false

/-- The physical solution starts at `p`. Membership in `H` is
required throughout a nonempty open interval of positive times. -/
def Enters (X : Space → Space) (p : Space) (H : Set Space) : Prop :=
  ∃ t > (0 : ℝ), ∃ γ : ℝ → Space, γ 0 = p ∧
    Leaf.RegularRun X sphere (Icc 0 t) γ ∧ MapsTo γ (Ioo 0 t) H

/-- The incoming point may be the omitted pole. The outgoing cell
is a regular band or tangent arc. It is unique among *all* cells
and its closure contains the entire cell of the initial point. -/
def Outgoing (X : Space → Space) (K : Set (Set Plane)) (g : Set Plane → Bool) : Prop :=
  let J := insert {omitted} (interiors K)
  ∀ p ∈ sphere, X p ≠ 0 →
    ∃ H ∈ interiors (selected (planeField X) K g false),
      Enters X p H ∧ (∀ D ∈ J, Enters X p D → D = H) ∧
      (∀ D ∈ J, p ∈ D → D ⊆ closure H) ∧
      ∀ t > (0 : ℝ), ∀ γ : ℝ → Space, γ 0 = p → Leaf.RegularRun X sphere (Icc 0 t) γ →
        ∃ δ > (0 : ℝ), δ ≤ t ∧ MapsTo γ (Ioo 0 δ) H

def OutgoingClaims : Prop :=
  ∀ X, AnalyticField X → ∀ K g, Planar (planeField X) K g → Outgoing X K g

end Speissegger.Strata
