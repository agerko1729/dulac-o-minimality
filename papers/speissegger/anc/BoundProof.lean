module
public import BoundUniform
public import GlobalUnique

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Speissegger.Bounds
open Question FamilyQuestion
set_option autoImplicit false

open DulacOmin GlobalSections

/-- The isolated-orbit bound follows by applying the common component
    theorem to the diagonals of the full-surface return graphs. -/
theorem of_families {U : Set (ℝ → ℝ)} (hL : Interprets sourceAtoms (expanded U))
    (h : GlobalSections.Families (expanded U)) : Claim := by
  intro A _ _ _
  constructor
  · intro V D hv hr
    obtain ⟨m,W,hW,hcover⟩ := (h A).1 V D hv hr
    refine sum_bound hL (fun _ _ _ => plane_unique hr) (fun _ => id)
      (fun _ a z => V (a,z)) W hW ?_
    simpa only [CycleQuestion.sectionImage,image_id] using hcover
  intro V D hv hr
  obtain ⟨m,n,W,hW,hcover⟩ := (h A).2 V D hv hr
  exact sum_bound hL (fun _ _ _ => sphere_unique hr) (fun i => fromChart (n i))
    (fun i a => chartVelocity (n i) (fun z => V (a,z))) W (fun i => (hW i).2) hcover

end Speissegger.Bounds
