module

public import GlobalShadow
public import Speissegger.LocalCycles.Fixed

@[expose] public section
noncomputable section
open Set DulacOmin
namespace Speissegger.GlobalSections
open Question
open FamilyQuestion (fibre Given Names)
set_option autoImplicit false

open Filter Topology
open CycleQuestion (LimitCycle)
open LocalCycles (stays)
variable {X : Plane → Plane} {S H C : Set Plane} {x : Plane} {u : ℝ}

theorem return_of_moving (hr : COne.Regular X) (hs : Transversal X S) (hx : x ∈ S)
    (hc : Moving X C) (hsub : C ⊆ H) (hm : x ∈ C) : stays X S H x x := by
  obtain ⟨T,η,h,he⟩ := moving_circuit hr hc hm
  have hseg := h.travel hx (he.symm ▸ hs.single hr hc)
  exact ⟨hsub hm,hsub hm,T,η,⟨hseg.lt,hseg.deriv,hseg.regular,
    fun t ht => ⟨hsub (hseg.inside _ ht).1,(hseg.inside _ ht).2⟩⟩,h.start,h.stop⟩

def mark (X : Plane → Plane) (S H : Set Plane) (u : ℝ) :=
  ∃ x ∈ S, x.1 = u ∧ ∃ C, Moving X C ∧ C ⊆ H ∧ x ∈ C

theorem Transversal.abscissa (h : Transversal X S) (hx : x ∈ S) {U : Set Plane} (hu : U ∈ 𝓝 x) :
    ∀ᶠ u in 𝓝 x.1, ∀ z ∈ S, z.1 = u → z ∈ U := by
  obtain ⟨I,f,_,_,hd,_,rfl,_⟩ := h
  obtain ⟨t,ht,rfl⟩ := hx
  filter_upwards [(continuousAt_id.prodMk (hd t ht).continuousAt) hu] with u hv
  rintro _ ⟨v,_,rfl⟩ rfl
  exact hv

/-- Isolation of a return point is equivalent to isolation of the
whole orbit among regular periodic orbits. -/
theorem isolated_mark (hr : COne.Regular X) (hs : Transversal X S)
    (ho : IsOpen H) :
    (mark X S H u ∧ ∀ᶠ v in 𝓝 u, mark X S H v → v = u) ↔
      ∃ x ∈ S, x.1 = u ∧ ∃ C, LimitCycle (Live X) X C ∧ C ⊆ H ∧ x ∈ C := by
  constructor
  · rintro ⟨⟨x,hx,rfl,C,hC,hH,hxc⟩,he⟩
    let W := {z : Plane | mark X S H z.1 → z.1 = x.1}
    have hw : W ∈ 𝓝 x := continuous_fst.continuousAt he
    let K := {z ∈ H | ∀ D, Moving X D → D ⊆ H → z ∈ D → D = C}
    have hK : C ⊆ interior K := by
      intro p hp
      apply mem_interior_iff_mem_nhds.mpr
      filter_upwards [shadow hr hs hC hp hxc hx ho hH hw,ho.mem_nhds (hH hp)] with z h hz
      refine ⟨hz,fun D hD hsub hm => ?_⟩
      obtain ⟨q,⟨hq,hq'⟩,hw,_⟩ := h D hD hm
      have heq := hs.project hq' hx (hw ⟨q,hq',rfl,D,hD,hsub,hq⟩)
      exact moving_unique hr hD hC ⟨x,heq ▸ hq,hxc⟩
    refine ⟨x,hx,rfl,C,⟨hC,interior K,isOpen_interior,hK,?_⟩,hH,hxc⟩
    intro D hD hsub
    have hp : Dulac.IsPeriodicOrbit X D := hD.1
    obtain ⟨z,hz⟩ := hp.isConnected.nonempty
    exact (interior_subset (hsub hz)).2 D hD (fun _ h => (interior_subset (hsub h)).1) hz
  rintro ⟨x,hx,rfl,C,⟨hC,U,hU,hCU,his⟩,hH,hxc⟩
  refine ⟨⟨x,hx,rfl,C,hC,hH,hxc⟩,?_⟩
  have hnear := shadow hr hs hC hxc hxc hx hU hCU univ_mem
  filter_upwards [hs.abscissa hx hnear] with v hv
  rintro ⟨z,hz,he,D,hD,_,hm⟩
  obtain ⟨p,hp,_,hh⟩ := hv z hz he D hD hm
  have heq := his D hD (hh (hs.single hr hD hp ⟨hm,hz⟩))
  exact he.symm.trans (congrArg Prod.fst (hs.single hr hC ⟨heq ▸ hm,hz⟩ ⟨hxc,hx⟩))

end Speissegger.GlobalSections
