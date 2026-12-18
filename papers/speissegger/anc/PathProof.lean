module
public import PathQuestion
import Mathlib.Topology.Order.IntermediateValue

@[expose] public section
noncomputable section
open Set Topology
namespace Speissegger.PathMatch
set_option autoImplicit false

theorem verified : Claim := by
  intro E _ d γ η T e ht hd hg he
  let l : unit := ⟨0,le_rfl,zero_le_one⟩
  let r : unit := ⟨1,zero_le_one,le_rfl⟩
  let J := Icc (0:ℝ) T
  constructor
  · rintro ⟨f,hc,hm,hl,hr,hnear⟩
    have hj : MapsTo f unit J := by
      intro t hp
      have h₁ := hm.monotoneOn l.property hp hp.1
      have h₂ := hm.monotoneOn hp r.property hp.2
      exact ⟨hl.symm ▸ h₁,hr ▸ h₂⟩
    let F : unit → J := fun t => ⟨f t,hj t.property⟩
    have hs : StrictMono F := fun x y h => hm x.property y.property h
    have hf : Function.Surjective F := by
      rintro ⟨t,ht'⟩
      have hi : t ∈ Icc (f 0) (f 1) := by rwa [hl,hr]
      obtain ⟨s,hp,eq⟩ := intermediate_value_Icc zero_le_one hc hi
      exact ⟨⟨s,hp⟩,Subtype.ext eq⟩
    let A := Equiv.ofBijective F ⟨hs.injective,hf⟩
    have ha : Continuous A := hc.domRestrict.subtype_mk _
    let H : unit ≃ₜ J := ha.homeoOfEquivCompactToT2
    have err : ContinuousOn (fun t => d (η (f t)) (γ t)) unit :=
      hd.comp_continuousOn ((he.comp hc hj).prodMk hg)
    have hk : IsCompact unit := isCompact_Icc
    obtain ⟨s,hp,hmax⟩ := hk.exists_isMaxOn ⟨0,l.property⟩ err
    exact ⟨H,hs,_,hnear s hp,fun t => hmax t.property⟩
  · rintro ⟨H,hm,c,hc,hnear⟩
    let f : ℝ → ℝ := fun t => if h : t ∈ unit then ↑(H ⟨t,h⟩) else 0
    have same (t : unit) : f t = (H t : ℝ) := dite_eq_left t.property
    have heq : unit.domRestrict f = (fun t => (H t : ℝ)) := funext same
    have hf : ContinuousOn f unit := by
      rw [continuousOn_iff_continuous_domRestrict,heq]
      exact continuous_subtype_val.comp H.continuous
    have hs : StrictMonoOn f unit := by
      intro x hx y hy h
      have v := hm (show (⟨x,hx⟩ : unit) < ⟨y,hy⟩ from h)
      change (H ⟨x,hx⟩ : ℝ) < (H ⟨y,hy⟩ : ℝ) at v
      rwa [← same,← same] at v
    obtain ⟨s,es⟩ := H.surjective (⟨0,le_rfl,ht.le⟩ : J)
    obtain ⟨t,et⟩ := H.surjective (⟨T,ht.le,le_rfl⟩ : J)
    have h₁ := hm.monotone (show l ≤ s from s.property.1)
    have h₂ := hm.monotone (show t ≤ r from t.property.2)
    rw [es] at h₁
    rw [et] at h₂
    have left : f 0 = 0 := (same l).trans (le_antisymm h₁ (H l).property.1)
    have right : f 1 = T := (same r).trans (le_antisymm (H r).property.2 h₂)
    refine ⟨f,hf,hs,left,right,?_⟩
    intro x hx
    have h := (hnear ⟨x,hx⟩).trans_lt hc
    rwa [← same] at h

end Speissegger.PathMatch
