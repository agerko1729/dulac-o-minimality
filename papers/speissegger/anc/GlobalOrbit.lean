module

public import GlobalFamilyQuestion
public import Speissegger.COne.Cutoff
public import Speissegger.COne.Unique
public import Speissegger.Cycles.Circuit
public import Speissegger.COne.Bands

@[expose] public section
noncomputable section
open Set DulacOmin
namespace Speissegger.GlobalSections
open Question
open FamilyQuestion (fibre Given Names)
set_option autoImplicit false

open Filter Topology
open CycleQuestion (Orbit LimitCycle Periodic)
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X Y : E → E} {M C D : Set E} {x : E}

def live (M : Set E) (X : E → E) := {z ∈ M | X z ≠ 0}

theorem periodic_transfer (hp : Periodic X C) (he : EqOn X Y C) : Periodic Y C := by
  obtain ⟨η,hd,hT,hne,rfl⟩ := hp
  exact ⟨η,fun t => (he (mem_range_self t)) ▸ hd t,hT,hne,rfl⟩

theorem periodic_nonzero (hp : Periodic X C) (hm : ∀ z ∈ C, ContDiffAt ℝ 1 X z) (hx : x ∈ C) : X x ≠ 0 := by
  obtain ⟨η,hd,_,⟨u,v,hne⟩,rfl⟩ := hp
  obtain ⟨q,hq⟩ := hx
  intro hh
  have he : EqOn η (fun _ => x) univ :=
    COne.Solution.uniqueOn ordConnected_univ (fun t _ => ⟨hd t,hm _ (mem_range_self _)⟩)
      (fun t _ => ⟨hh.symm ▸ hasDerivAt_const t x,hm x ⟨q,hq⟩⟩) (mem_univ q) hq
  exact hne ((he (mem_univ u)).trans (he (mem_univ v)).symm)

theorem transfer_limits {N : Set E} (h : ∀ C, Orbit M X C ↔ Orbit N Y C) (C : Set E) :
    LimitCycle M X C ↔ LimitCycle N Y C := by
  simp only [LimitCycle,h]

abbrev Live (X : Plane → Plane) := live univ X
abbrev Moving (X : Plane → Plane) := Orbit (Live X) X

section Plane
variable {X : Plane → Plane} {C D S : Set Plane} {x : Plane}

theorem live_open (hX : COne.Regular X) : IsOpen (Live X) := by
  change IsOpen (univ ∩ {z | X z ≠ 0})
  exact isOpen_univ.inter hX.open_nonzero

theorem moving_circuit (hX : COne.Regular X) (hc : Moving X C) (hx : x ∈ C) :
    ∃ T η, Cycles.Circuit X C x η T ∧ η '' Icc 0 T = C := by
  have hp : Dulac.IsPeriodicOrbit X C := hc.1
  obtain ⟨Y,hY,he⟩ := hX.extend hp.isCompact.isClosed (fun _ hz => (hc.2 hz).2)
  obtain ⟨T,η,hs,hh⟩ := Cycles.represents_global hY C (periodic_transfer hc.1 he.symm) Subset.rfl x hx
  exact ⟨T,η,⟨⟨hs.seg.lt,fun t ht => (he (hs.maps ht)) ▸ hs.seg.deriv t ht,
    fun _ ht => (hc.2 (hs.maps ht)).2,hs.seg.inside⟩,hx,hs.start,hs.stop⟩,hh⟩

theorem moving_unique (hX : COne.Regular X) (hc : Moving X C) (hd : Moving X D)
    (hm : (C ∩ D).Nonempty) : C = D := by
  have hp : Dulac.IsPeriodicOrbit X C := hc.1
  have hq : Dulac.IsPeriodicOrbit X D := hd.1
  obtain ⟨Y,hY,he⟩ := hX.extend (hp.isCompact.isClosed.union hq.isCompact.isClosed)
    (union_subset (fun _ hz => (hc.2 hz).2) (fun _ hz => (hd.2 hz).2))
  have h₁ : Dulac.IsPeriodicOrbit Y C := periodic_transfer hc.1 (he.symm.mono subset_union_left)
  exact h₁.eq_of_meet (periodic_transfer hd.1 (he.symm.mono subset_union_right)) hY.locallyLipschitz hm

theorem Transversal.empty : Transversal X ∅ := by
  exact ⟨∅,fun _ => 0,isOpen_empty,ordConnected_empty,fun _ h => h.elim,
    fun _ h => h.elim,(image_empty _).symm,fun _ h => h.elim⟩

theorem Transversal.transfer {Y : Plane → Plane} (h : Transversal X S) (he : EqOn X Y S) :
    Transversal Y S := by
  obtain ⟨I,f,ho,hi,hd,hc,rfl,ht⟩ := h
  exact ⟨I,f,ho,hi,hd,hc,rfl,fun t h => (he (mem_image_of_mem _ h)) ▸ ht t h⟩

theorem Transversal.connected (h : Transversal X S) : IsPreconnected S := by
  obtain ⟨I,f,_,hi,hf,_,rfl,_⟩ := h
  exact hi.isPreconnected.image _ fun t ht => (continuousAt_id.prodMk (hf t ht).continuousAt).continuousWithinAt

theorem Transversal.project (h : Transversal X S) : InjOn Prod.fst S := by
  obtain ⟨I,f,_,_,_,_,rfl,_⟩ := h
  rintro _ ⟨s,_,rfl⟩ _ ⟨t,_,rfl⟩ he
  exact congrArg (fun q => (q,f q)) he

theorem Transversal.live (h : Transversal X S) : S ⊆ Live X := by
  obtain ⟨I,f,_,_,_,_,rfl,ht⟩ := h
  rintro _ ⟨t,hu,rfl⟩
  refine ⟨mem_univ _,fun he => ht t hu ?_⟩
  simp [he]

theorem Transversal.single (h : Transversal X S) (hX : COne.Regular X) (hc : Moving X C) :
    (C ∩ S).Subsingleton := by
  have hl := h.live
  obtain ⟨I,f,_,hi,hd,hf,rfl,ht⟩ := h
  rintro _ ⟨hp,s,hs,rfl⟩ _ ⟨hq,t,ht',rfl⟩
  let J := uIcc s t
  have hj : J ⊆ I := hi.uIcc_subset hs ht'
  let L := COne.path f '' J
  have hL : IsCompact L := isCompact_uIcc.image_of_continuousOn
    (fun q h => (continuousAt_id.prodMk (hd q (hj h)).continuousAt).continuousWithinAt)
  have hC : Dulac.IsPeriodicOrbit X C := hc.1
  obtain ⟨Y,hY,he⟩ := hX.extend (hC.isCompact.isClosed.union hL.isClosed)
    (union_subset (fun _ hz => (hc.2 hz).2) (fun _ hz => (hl (image_mono hj hz)).2))
  have h₁ : Dulac.IsPeriodicOrbit Y C := periodic_transfer hc.1 (he.symm.mono subset_union_left)
  have h₂ : COne.Smooth f J := ⟨ordConnected_uIcc,fun _ h => hd _ (hj h),hf.mono hj⟩
  have hv : ∀ q ∈ J, COne.testDet Y f q ≠ 0 := by
    intro q hq
    unfold COne.testDet
    rw [he (mem_union_right C (mem_image_of_mem (COne.path f) hq))]
    simpa only [Dulac.det,COne.vector,COne.path,mul_one] using ht q (hj hq)
  have hh : (C ∩ L).Subsingleton := h₁.one_crossing_image hY h₂.interval h₂.derivative
    (continuousOn_const.prodMk h₂.cont) hv
  exact hh ⟨hp,s,left_mem_uIcc,rfl⟩ ⟨hq,t,right_mem_uIcc,rfl⟩

end Plane

end Speissegger.GlobalSections
