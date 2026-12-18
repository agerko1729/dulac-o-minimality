module
public import Speissegger.QuestionSigns
public import Speissegger.TwoConjectures

/-! # Progression by maximal regular trajectories in graph cells -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Speissegger.Leaf
open Question
set_option autoImplicit false

/-- The chart image lies on a vertical line or a differentiable graph.
No endpoint condition or monotonicity of the ordinate is imposed. -/
def GraphLike (I : Set ℝ) (γ : ℝ → Space) : Prop :=
  ∃ n ∈ sphere, (∀ t ∈ I, γ t ≠ pole n) ∧
    let u := fun t => intoChart n (γ t)
    ((∃ c : ℝ, ∀ t ∈ I, (u t).1 = c) ∨ ∃ g : ℝ → ℝ, ∀ t ∈ I,
      DifferentiableAt ℝ g (u t).1 ∧ (u t).2 = g (u t).1)

def GraphEnds : Prop :=
  ∀ X, AnalyticField X → ∀ a b γ, let I := times a b
    I.Nonempty → oriented X sphere I γ → GraphLike I γ →
    IsEmbedding (I.domRestrict γ) ∧
    ∃ p q, Tendsto γ (leftEnd a) (𝓝 p) ∧ Tendsto γ (rightEnd b) (𝓝 q) ∧
      external (γ '' I) = {p,q}

def RegularRun (X : Space → Space) (H : Set Space) (I : Set ℝ) (γ : ℝ → Space) :=
  ∀ t ∈ I, HasDerivAt γ (X (γ t)) t ∧ X (γ t) ≠ 0 ∧ γ t ∈ H

/-- No proper extension as a regular solution inside this cell. -/
def Maximal (X : Space → Space) (H : Set Space) (I : Set ℝ) (γ : ℝ → Space) :=
  ∀ (J : Set ℝ) (η : ℝ → Space), IsOpen J → J.OrdConnected → I ⊆ J →
    EqOn γ η I → RegularRun X H J η → J ⊆ I

def Cell (X : Space → Space) (H : Set Space) :=
  signCell X H ∨ ∀ a b γ, let I := times a b
    I.Nonempty → RegularRun X H I γ → Maximal X H I γ →
    GraphLike I γ ∨ (IsEmbedding (I.domRestrict γ) ∧ (external (γ '' I)).Finite)

def nextMaximal (X : Space → Space) (W : Set Space) (C : Set (Set Space)) (x y : Space) :=
  x ∈ W ∧ y ∈ W ∧ x ≠ y ∧ X x ≠ 0 ∧ X y ≠ 0 ∧
  ∃ H ∈ C, ∃ (a b : Option ℝ) (γ : ℝ → Space), let I := times a b
    I.Nonempty ∧ RegularRun X H I γ ∧ Maximal X H I γ ∧
      MapClusterPt x (leftEnd a) γ ∧ y ∈ external (γ '' I)

def maximalGraph (X : Space → Space) (W : Set Space) (C : Set (Set Space)) :=
  {z : Space × Space | nextMaximal X W C z.1 z.2 ∨
    ((¬∃ y, nextMaximal X W C z.1 y) ∧ z.2 = 0)}

def Identification : Prop :=
  ∀ X W C, AnalyticField X → Sections W C → (∀ H ∈ C, Cell X H) →
    (∀ x y, nextMaximal X W C x y ↔ next X W C x y) ∧
    maximalGraph X W C = forwardGraph X W C ∧
    (∀ x y, nextMaximal X W C x y ↔ Plain.Next X W C x y)

def Claims : Prop := GraphEnds ∧ Identification

end Speissegger.Leaf
