module
public import ExtraUniform
public import Speissegger.SurfaceAnswer
public import Speissegger.LocalCycles.Named

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Speissegger.Extra
open Question FamilyQuestion
set_option autoImplicit false

open DulacOmin
variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    {U : Set (ℝ → ℝ)}

private theorem planar_local (hL : Interprets sourceAtoms (expanded U)) {V : A × Plane → Plane}
    {D : Set (A × Plane)} (hm : Recovery.MonotoneFamily sourceAtoms (D.indicator V))
    (hr : ∀ a, COne.Regular (fun z => D.indicator V (a,z))) (hv : DefMap sourceAtoms univ (D.indicator V)) :
    SurfaceQuestion.Local (expanded U) V D univ distance := by
  intro P a γ hP _ hg hc _ hx hy
  have he : P ×ˢ (univ : Set Plane) = Prod.fst ⁻¹' P := by ext; simp
  have h₀ := hx.regular
  have h₁ := hy.regular
  rw [he] at h₀ h₁
  obtain ⟨B,hB,hs,hb,δ,hδ,h⟩ := COne.Planar.exact_local_within hm hr hv (hP.definable hL)
    Frechet.Gauge.euclidean_compatible (hg.definable hL) hc h₀.continuous h₁.continuous h₀.regular h₁.regular
  refine ⟨B,hB,hs,names hb,δ,hδ,fun Y hY => ?_⟩
  rw [SurfaceQuestion.plane_graph]
  obtain ⟨h₁,h₂⟩ := h Y (hY.definable hL)
  exact ⟨names h₁,names h₂⟩

private theorem planar (hL : Interprets sourceAtoms (expanded U)) {V : A × Plane → Plane}
    {D : Set (A × Plane)} (hm : Recovery.MonotoneFamily sourceAtoms (D.indicator V))
    (hr : ∀ a, COne.Regular (fun z => D.indicator V (a,z))) (hv : DefMap sourceAtoms univ (D.indicator V)) :
    Local (expanded U) V D univ distance := by
  apply uniform hL
  intro C _ _ _
  let p : A × C → A := Prod.fst
  have hp : DefMap sourceAtoms univ p := DefMap.var.fst
  change SurfaceQuestion.Local (expanded U) (V ∘ COne.parameterMap p) (COne.parameterMap p ⁻¹' D) univ distance
  apply planar_local hL <;> rw [← COne.pull_indicator]
  · exact COne.pull_monotone hm hp
  · exact fun q => hr (p q)
  exact (COne.parameterMap_definable hp).map hv

private theorem spherical (hL : Interprets sourceAtoms (expanded U)) {V : A × Space → Space}
    {D : Set (A × Space)} (hv : COne.Spherical.ProjectedData (D.indicator V)) :
    Local (expanded U) V D sphere CycleQuestion.chord := by
  apply uniform hL
  intro C _ _ _
  let p : A × C → A := Prod.fst
  have hp : DefMap sourceAtoms univ p := DefMap.var.fst
  change SurfaceQuestion.Local (expanded U) (V ∘ COne.parameterMap p)
    (COne.parameterMap p ⁻¹' D) sphere CycleQuestion.chord
  exact SurfaceQuestion.spherical hL (by rw [← COne.pull_indicator]; exact hv.pull hp)

theorem families (hL : Interprets sourceAtoms (expanded U)) : Families (expanded U) := by
  constructor
  · intro X _ _ _
    constructor
    · intro V D hv hr
      exact planar hL (COne.monotone_family hv.global hr) (COne.RegularDomain.extended hr)
        (COne.indicator_definable hv.global.definable)
    intro V D hv hr
    exact spherical hL (COne.Spherical.projected_data Subanalytic.Phase.coverage hv.global ⟨hr.1,hr.2.1,hr.2.2⟩)
  intro k
  constructor
  · have hp := LocalCycles.polynomial_global k
    apply planar hL <;> rw [indicator_univ]
    · exact hp.mono
    · exact fun a z _ => (hp.regular a).contDiffAt
    exact hp.named
  exact spherical hL (by rw [indicator_univ]; exact SurfaceQuestion.coefficients k)

end Speissegger.Extra
