module
public import RayQuestion
public import Speissegger.Answer.Quadratic
public import Speissegger.FamilyAnswer.Language

@[expose] public section
noncomputable section
open Set Filter Speissegger.Question Speissegger.FamilyQuestion
namespace Speissegger.Paper
set_option autoImplicit false

theorem rays (U : Set (ℝ → ℝ)) : Rays (expanded U) := by
  intro D k G a P _ _ hp hs ht hG hb
  let s : Regular.Series := ⟨a,hp,hs,ht,P⟩
  have h : s.Represents D k G := ⟨hG.analyticOnNhd (region_open D k),hb⟩
  constructor
  · intro g hg
    obtain ⟨b,hb,hdef⟩ := Regular.definable_ray h hg
    exact ⟨b,hb,names hdef⟩
  intro f hf
  have he : Regular.HasExpansion f := ⟨D,k,s,G,h,hf⟩
  obtain ⟨b,hb,hdef⟩ := he.definable
  exact ⟨b,hb,names hdef⟩

end Speissegger.Paper
