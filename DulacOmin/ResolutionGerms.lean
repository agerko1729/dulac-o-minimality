module

public import DulacOmin.ResolutionBoxes
public import DulacOmin.ResolutionPassage

@[expose] public section

/-!
# The analytic hypotheses on a resolution chart

The data below are local at a single point of the exceptional fiber.
They contain no definability or uniform finiteness assumptions. In
§8.2 these data are obtained after planar
resolution of singularities and exclusion of dicritical components
and of sinks and sources. `DulacOmin.ResolutionNormal` derives the
exclusions and these chart data from normal-crossing resolution.
Existence of that resolution is an external hypothesis.
-/

noncomputable section
open Set Function Filter Topology Dulac Dulac.Surface Hilbert16.Interior.Bridge

namespace DulacOmin.Resolution

variable {M : Type} [TopologicalSpace M]

/-- Coordinates at a point of the exceptional fiber. Off this fiber
the analytic projection has a differentiable inverse on the open
projected chart. Its differential takes the chart field to a
nonzero multiple of the original field. -/
structure ChartGerm (V : Plane → Plane) (U : Set Plane) (proj : M → Plane) (x : M) where
  coord : M → Plane
  cont : ContinuousAt coord x
  center : coord x = 0
  K : Set Plane
  nbhd : K ∈ 𝓝 0
  Y : Plane → Plane
  analyticY : AnalyticOnNhd ℝ Y K
  elementary : Y 0 ≠ 0 ∨ Transport.Elementary Y
  π : Plane → Plane
  analytic : AnalyticOnNhd ℝ π K
  into : MapsTo π K U
  agrees : ∀ᶠ y in 𝓝 x, proj y = π (coord y)
  C : Set Plane
  openC : IsOpen C
  regular : ∀ y ∈ C, V y ≠ 0
  inv : Plane → Plane
  proj_mem : MapsTo π (offDivisor K π) C
  inv_mem : MapsTo inv C (offDivisor K π)
  inv_diff : ∀ y ∈ C, DifferentiableAt ℝ inv y
  left : ∀ x ∈ offDivisor K π, inv (π x) = x
  right : ∀ y ∈ C, π (inv y) = y
  speed : ∀ x ∈ offDivisor K π, ∃ r : ℝ, r ≠ 0 ∧ fderiv ℝ π x (Y x) = r • V (π x)
  invariant : ∀ {x y}, Runs Y K x y → π x ≠ 0 → π y ≠ 0

variable {T : Set Atom} {V : Plane → Plane} {U : Set Plane} {proj : M → Plane} {x : M}

theorem ChartGerm.rectangle (A : ChartGerm V U proj x) (hs : Supply T)
    (ha : AnalyticOnNhd ℝ V U) :
    ∃ (C : Set Plane) (s : Fin 4 → Side U), IsOpen C ∧ C ⊆ U ∧
      Definable T {p : Plane × Plane | Tangency.SameLeaf V C p.1 p.2} ∧
      frontier C ⊆ {0} ∪ ⋃ i, (s i).trace ∧
      ∀ᶠ y in 𝓝 x, proj y ≠ 0 → proj y ∈ C := by
  have hY : (AnalyticAt ℝ A.Y 0 ∧ A.Y 0 ≠ 0) ∨ Transport.Elementary A.Y :=
    A.elementary.imp_left (fun h => ⟨A.analyticY _ (mem_of_mem_nhds A.nbhd),h⟩)
  obtain ⟨K,hK,h₀,hsub,hr⟩ := rectangles hs hY A.nbhd
  have hK' : K ⊆ A.K := subset_closure.trans hsub
  have hOff : offDivisor K A.π ⊆ offDivisor A.K A.π := fun _ hx => ⟨hK' hx.1,hx.2⟩
  let C := A.C ∩ A.inv ⁻¹' K
  have hC : IsOpen C := isOpen_iff_mem_nhds.mpr fun y hy =>
    inter_mem (A.openC.mem_nhds hy.1) ((A.inv_diff _ hy.1).continuousAt (hK.isOpen.mem_nhds hy.2))
  have hm : MapsTo A.π (offDivisor K A.π) C := by
    intro y hy
    exact ⟨A.proj_mem (hOff hy),show A.inv (A.π y) ∈ K by rw [A.left y (hOff hy)]; exact hy.1⟩
  have hU : C ⊆ U := fun y hy => (A.right y hy.1) ▸ A.into (A.inv_mem hy.1).1
  let D : LiftData T V C := {
    K := K, Y := A.Y, π := A.π, inv := A.inv
    openK := hK.isOpen, compact := hK.compact, chart := hK.definable, passage := hr
    analyticY := A.analyticY.mono hK', proj := A.analytic.mono hsub
    openC := hC, analyticV := ha.mono hU, regular := fun y hy => A.regular _ hy.1
    proj_mem := hm, inv_mem := fun _ hy => ⟨hy.2,(A.inv_mem hy.1).2⟩
    inv_diff := fun _ hy => A.inv_diff _ hy.1
    left := fun _ hy => A.left _ (hOff hy), right := fun _ hy => A.right _ hy.1
    speed := fun _ hy => A.speed _ (hOff hy)
    invariant := fun h => A.invariant (Cone.runs_mono h hK') }
  obtain ⟨s,hb⟩ := D.side_cover hK (fun _ hy => A.into (hsub hy))
  refine ⟨C,s,hC,hU,Lifted.definable ⟨D⟩,hb,?_⟩
  have he : ∀ᶠ y in 𝓝 x, A.coord y ∈ K :=
    A.cont (hK.isOpen.mem_nhds (A.center.symm ▸ h₀))
  filter_upwards [he,A.agrees] with y hy heq hz
  rw [heq] at hz ⊢
  exact hm ⟨hy,hz⟩

end DulacOmin.Resolution
