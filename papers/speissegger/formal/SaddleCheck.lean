module

public import AnalyticSaddle

/-! # Check both analytic conclusions of Dulac §8.2 without resolution -/

@[expose] public section
noncomputable section
open Set Filter Topology Dulac Dulac.Surface Hilbert16.Interior.Bridge
namespace DulacOmin

/-- This restates the prescribed transitions and actual first hits using
the original physical sections, at any centre in the orbital chart. -/
def AnalyticChartClaims : Prop :=
  ∀ (V : Plane → Plane) (U Z : Set Plane) (e : U ≃ₜ Z) (o : Plane),
    Resolution.OrbitalChart V U Z e → IsOpen U → IsOpen Z → o ∈ U → AnalyticOnNhd ℝ V U →
    (∃ W, IsOpen W ∧ o ∈ W ∧ W ⊆ U ∧ ∀ (s t : Resolution.Section V U) (D : ℝ → ℝ),
      (∀ x ∈ s.interval, D x ∈ t.interval ∧
        Runs V (Cone.regular V W) (s.curve x) (t.curve (D x))) →
      DefMap sourceAtoms s.interval D) ∧
    ∀ (C : Transport.Model.Sector V o) (i j : ℝ → Plane), C.Gates i j →
      ∃ d b f, C.Realizes i j f d b ∧ Tendsto f (𝓝[>] 0) (𝓝[>] 0) ∧
        DefMap sourceAtoms (Ioo 0 d) f

theorem analytic_charts : AnalyticChartClaims :=
  fun _ _ _ _ _ he hu hz ho ha =>
    ⟨analytic_topological_saddle he hu hz ho ha,fun _ _ _ hg =>
      analytic_saddle_transition he hu hz ho ha hg⟩

end DulacOmin
