module
public import LeafQuestion
public import Speissegger.QuestionOrientation

/-! # Locating the other regular end when gates and cells cover the regular locus -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Speissegger.LeafGate
open Question Leaf
set_option autoImplicit false

/-- Away from the transverse cells, a regular point is interior to an open
cell or lies in a cell carrying a local regular tangent parametrization.
An affine restriction and reversal can give the indicated midpoint. -/
def Coverage (X : Space → Space) (W : Set Space) (C : Set (Set Space)) :=
  (∀ H ∈ C, ∀ D ∈ C, H ≠ D → Disjoint H D) ∧
  ∀ p ∈ sphere, X p ≠ 0 → p ∉ W → ∃ D ∈ C,
    D ∈ 𝓝[sphere] p ∨ ∃ γ : ℝ → Space,
      positiveTangent X D (Icc 0 1) γ ∧ γ (1/2) = p

/-- No gate test is imposed on y. -/
def nextEnd (X : Space → Space) (W : Set Space) (C : Set (Set Space)) (x y : Space) :=
  x ∈ W ∧ x ≠ y ∧ X x ≠ 0 ∧ X y ≠ 0 ∧
  ∃ H ∈ C, ∃ (a b : Option ℝ) (γ : ℝ → Space), let I := times a b
    I.Nonempty ∧ RegularRun X H I γ ∧ Maximal X H I γ ∧
      MapClusterPt x (leftEnd a) γ ∧ y ∈ external (γ '' I)

def endGraph (X : Space → Space) (W : Set Space) (C : Set (Set Space)) :=
  {z : Space × Space | nextEnd X W C z.1 z.2 ∨
    ((¬∃ y, nextEnd X W C z.1 y) ∧ z.2 = 0)}

def Claims : Prop :=
  ∀ X W C, AnalyticField X → Sections W C → (∀ H ∈ C, Cell X H) → Coverage X W C →
    (∀ x y, nextEnd X W C x y ↔ Plain.Next X W C x y) ∧
    endGraph X W C = forwardGraph X W C

end Speissegger.LeafGate
