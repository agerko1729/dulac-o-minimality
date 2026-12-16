module

public import DulacOmin.Resolution
public import DulacOmin.ResolutionInvariant

@[expose] public section

/-!
# From planar resolution to regular and saddle charts

The geometric existence input is a proper local projection, with
normal crossings and with regular or isolated singular chart
generators whose linear part is non-nilpotent. The hypotheses
specify neither invariance of the divisor nor the signs or reality
of the eigenvalues. Those properties follow from the orbital chart.
-/

noncomputable section
open Set Filter Topology Dulac
namespace DulacOmin.Resolution

variable {M : Type} [TopologicalSpace M]

/-- Local geometric input from planar resolution. On a plane a
linear operator is nilpotent precisely when its square vanishes. -/
structure NormalGerm (V : Plane → Plane) (U : Set Plane) (proj : M → Plane) (x : M)
    extends NormalProjection V U where
  coord : M → Plane
  cont : ContinuousAt coord x
  center : coord x = 0
  agrees : ∀ᶠ y in 𝓝 x, proj y = π (coord y)
  isolated : Y 0 = 0 → ∀ᶠ y in 𝓝 0, Y y = 0 → y = 0
  linear : Y 0 = 0 → ∃ v, fderiv ℝ Y 0 (fderiv ℝ Y 0 v) ≠ 0

structure NormalResolution (V : Plane → Plane) (U : Set Plane) (proj : M → Plane) : Prop where
  cont : Continuous proj
  onto : range proj ∈ 𝓝 (0 : Plane)
  proper : ∃ K ∈ 𝓝 (0 : Plane), IsCompact (proj ⁻¹' K)
  charts : ∀ x, proj x = 0 → Nonempty (NormalGerm V U proj x)

variable {V : Plane → Plane} {U W : Set Plane} {proj : M → Plane} {x : M} {F : Plane → ℝ}

def NormalGerm.toChart (A : NormalGerm V U proj x) (h : FirstIntegral V U F) :
    ChartGerm V U proj x where
  coord := A.coord
  cont := A.cont
  center := A.center
  K := A.K
  nbhd := A.openK.mem_nhds A.base
  Y := A.Y
  analyticY := A.analyticY
  elementary := by
    by_cases hz : A.Y 0 = 0
    · exact .inr (A.toNormalProjection.elementary h hz (A.isolated hz) (A.linear hz))
    exact .inl hz
  π := A.π
  analytic := A.analytic
  into := A.into
  agrees := A.agrees
  C := A.C
  openC := A.openC
  regular := A.regular
  inv := A.inv
  proj_mem := A.proj_mem
  inv_mem := A.inv_mem
  inv_diff := A.inv_diff
  left := A.left
  right := A.right
  speed := A.speed
  invariant := A.toNormalProjection.invariant h

theorem NormalResolution.resolved (h : NormalResolution V U proj) (hf : FirstIntegral V U F) :
    Resolved V U proj := by
  refine ⟨h.cont,h.onto,h.proper,fun x hx => ?_⟩
  obtain ⟨A⟩ := h.charts x hx
  exact ⟨A.toChart hf⟩

theorem NormalResolution.of_chart (h : NormalResolution V U proj) {e : U ≃ₜ W}
    (he : OrbitalChart V U W e) (hu : IsOpen U) (hw : IsOpen W) (ha : AnalyticOnNhd ℝ V U) :
    Resolved V U proj :=
  h.resolved (he.integral hu hw ha)

end DulacOmin.Resolution
