module

public import PeriodGeometry.RealSystem
public import PeriodGeometry.Pullback
public import PeriodGeometry.Projection

@[expose] public section

/-!
# Horizontal branches after an analytic change of base

The change of base need not be injective or preserve dimension.
Agreement of the original and chart parameters on a sign locus
suffices to transport a differentiable branch.
-/

noncomputable section

set_option autoImplicit false

open Set Filter Matrix SharpLN SharpLN.LN SharpPeriods.Exponential
open SharpPeriods.Boxes SharpPeriods.Boxes.Cover
open scoped Topology

namespace SharpPeriods.Horizontal.Ordinary

variable {k r n s : ℕ} {B : Ordinary k r} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {U : Set E} {φ : E → Space k} {X : E → Vector r} (Y : B.RealSolution U φ X)

include Y in
theorem RealSolution.branch {R : ℝ} (C : B.Chart n s R)
    {α : Type*} [TopologicalSpace α] {W : Set α} {p : α → E} {z : α → Space n}
    (hp : ContinuousOn p W) (hz : ContinuousOn z W)
    (hc : ∀ t ∈ W, z t ∈ regularDisc n s 1 → p t ∈ U ∧ φ (p t) = C.map (z t)) :
    C.system.Branch W z (fun t => X (p t)) := by
  intro t ht hi
  obtain ⟨hu,he⟩ := hc t ht hi
  obtain ⟨V,ho,_,hv,Z,hZ,hg⟩ := Y.germ hu
  have hs : z t ∈ C.source V :=
    ⟨⟨fun i => (hi.1 i).trans C.radius,hi.2⟩,by simpa only [mem_preimage,← he] using hv⟩
  refine ⟨C.source V,C.source_open ho,inter_subset_left,hs,_,C.section_pull hZ,?_⟩
  have hreg : ∀ᶠ y in 𝓝[W] t, z y ∈ regularDisc n s 1 :=
    hz t ht ((disc_open.inter regular_open).mem_nhds hi)
  filter_upwards [(hp t ht).eventually hg,hreg,self_mem_nhdsWithin] with y hxy hyr hy
  exact hxy.trans (congrArg Z (hc y hy hyr).2)

variable {l m d L v h a b D : ℕ} (C : B.Chart n s 16) (P : Presentation C.system l)
  (Q : SectorTests v n m l h a b) (H : ComplexSystem n m s d L 16)
  (p : RealSpace (a+(n+n)) → E) (W : Set (RealSpace (a+(n+n))))

include Y in
theorem RealSolution.cost (hc : LeftCoefficients H P.left)
    (he : ∀ i, CircleSpectrum (C.system.monodromy i)) (hw : FiberDescent.SignBudget id W D)
    (hp : ContinuousOn p W)
    (hl : ∀ t ∈ W, Grid.join t ∈ regularDisc n s 1 → p t ∈ U ∧ φ (p t) = C.map (Grid.join t)) :
    Psi v (P.projection Q H (fun t => X (p t)) W) (Presentation.format n m s l r d L a v)
      (Presentation.degree n s l r L b a D) :=
  P.projection_cost Q H _ W hc he hw (Y.branch C hp Grid.join_continuous.continuousOn hl)

end SharpPeriods.Horizontal.Ordinary