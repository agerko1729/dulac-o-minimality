module
public import PuiseuxInput
public import PuiseuxMotion
public import PuiseuxSheet
public import Speissegger.Recovery

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Speissegger.Puiseux
set_option autoImplicit false

open Dulac Hilbert16 Hilbert16.Interior Hilbert16.Interior.Scene
open Hilbert16.Projection

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {a : A} {V : A × Question.Plane → Question.Plane}

theorem fixed_covered (hv : AnalyticOnNhd ℝ V ({a} ×ˢ Metric.closedBall 0 1))
    (U : Generic (Recovery.compactSystem {a} V hv).Index) :
    Scalar.covered (Recovery.compactSystem {a} V hv) U := by
  have hr := Analytic.compact_regular isCompact_singleton hv U
  obtain ⟨C,hc,h⟩ := fixed_inputs hv U hr
  have hw : Track U (fun z => (Test.field (Recovery.compactSystem {a} V hv) z).2) := by
    let P := Patch.whole U
    exact ⟨P,(Recovery.compact_velocity isCompact_singleton hv).snd.restrict P.decides.yes fun _ _ h => h.1⟩
  exact h.elim (Test.regular_chart C hc hr hw) (Test.annular_chart C hc hr hw)

/-- Compactness selects finitely many terminal rules with written entries. -/
theorem fixed_partition (hv : AnalyticOnNhd ℝ V ({a} ×ˢ Metric.closedBall 0 1))
    {M : Set Bridge.Atom} (hs : Bridge.Supply M) :
    ∃ P : FiniteSpace, ∃ T : Recovery.Partition (Recovery.compactSystem {a} V hv) P.X,
      ∀ i, Bridge.WrittenEntry M (T.chart i).entry :=
  Recovery.written_partition _ (fun U => fixed_covered hv U M hs)

theorem fixed_coverage (a : A) : Recovery.CompactCoverage {a} :=
  fun _ hv _ U => fixed_covered hv U

end Speissegger.Puiseux
