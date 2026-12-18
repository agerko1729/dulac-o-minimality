import Short.SeamBase

noncomputable section
namespace Short.Kneser.Seam
open Complex Set Filter MeasureTheory
open scoped Topology Interval
set_option autoImplicit false

/-- A logarithmic singularity in a region with two missing vertices. -/
def EndBound (L : ℂ) (F : ℂ → ℂ) (c : ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ᶠ z in 𝓝[interiorTile L] L,
    ‖F z + (Real.log ‖z-L‖ : ℂ) * c‖ ≤ ε * (-Real.log ‖z-L‖) +
      C * (1 + ‖z-L‖/(z.re - L.re) + ‖z-L‖/(‖L‖ - ‖z‖))

end Short.Kneser.Seam
