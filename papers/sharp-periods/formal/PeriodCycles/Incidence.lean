module

public import PeriodCycles.Tests
public import PeriodCycles.Area
public import PeriodDomains.Fibers
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

@[expose] public section

/-!
# Connected fibers of projected simplex maps

Decompose the graph with the output coordinates first. Its
cylindrical cells have connected fibers. The source projection
is injective on the graph, so its images of cells are Borel.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Cycles

open SharpLN.LN Set MeasureTheory Boxes SharpLN.Delineation Volumes

namespace Area

variable {n q m D : ℕ} {S : Set (RealSpace n)} {f : RealSpace n → RealSpace n}

def countBound (n D : ℕ) := (price n D + 2)^SharpLN.FiberDescent.componentExponent n

def BoundedCover (f : RealSpace n → RealSpace n) (S : Set (RealSpace n)) (M : ℕ) : Prop :=
  ∃ N ≤ M, ∃ U : Fin N → Set (RealSpace n),
    (⋃ i, U i) = S ∧ (∀ i, MeasurableSet (U i)) ∧ ∀ i, connectedFibers f (U i)

theorem BoundedCover.finite {M : ℕ} (h : BoundedCover f S M) : FiniteCover f S := by
  obtain ⟨N,_,h⟩ := h
  exact ⟨N,h⟩

theorem bounded_of_incidence {R : Set (RealSpace (n+q))} {a : RealSpace (n+q) → RealSpace n}
    (hR : Signs R D) (ha : Continuous a) (hi : InjOn a R) (he : a '' R = S)
    (hf : ∀ z ∈ R, f (a z) = initial z) : BoundedCover f S (countBound (n+q) D) := by
  classical
  obtain ⟨s,hc,hd,hs⟩ := Tests.budget hR
  obtain ⟨t,ht,hb,hc⟩ := cylindrical s ⟨hc,hd⟩
  let I := {C ∈ range (region t) | C ⊆ R}
  let _ : Fintype I := ((regions_finite t).subset (fun _ h => h.1)).fintype
  let U (i : I) := a '' i.val
  have hu : (⋃ i, U i) = S := by
    rw [← he]
    refine subset_antisymm (iUnion_subset fun i => image_mono i.prop.2) ?_
    rintro _ ⟨x,hx,rfl⟩
    have hx' : region t x ⊆ R := fun y hy => (hs x y (reg_mono ht x hy)).mp hx
    exact mem_iUnion_of_mem (⟨region t x,mem_range_self x,hx'⟩ : I) ⟨x,reg_refl _ _,rfl⟩
  have hm (i : I) : MeasurableSet (U i) := by
    have hb : MeasurableSet i.val := by
      obtain ⟨x,hx⟩ := i.prop.1
      rw [← hx]
      exact Tests.measurable_region _ _
    exact hb.image_of_measurable_injOn ha.measurable (hi.mono i.prop.2)
  have hh (i : I) : connectedFibers f (U i) := by
    intro y
    let h := Nat.le_add_right n q
    have heq : {x ∈ U i | f x = y} = a '' Boxes.slice h i.val y := by
      ext x
      constructor
      · rintro ⟨⟨z,hz,rfl⟩,hw⟩
        exact ⟨z,⟨hz,(hf z (i.prop.2 hz)).symm.trans hw⟩,rfl⟩
      · rintro ⟨z,⟨hz,hw⟩,rfl⟩
        exact ⟨⟨z,hz,rfl⟩,(hf z (i.prop.2 hz)).trans hw⟩
    rw [heq]
    apply IsPreconnected.image _ _ ha.continuousOn
    rcases (Boxes.slice h i.val y).eq_empty_or_nonempty with he | ⟨w,hw,hy⟩
    · rw [he]; exact isPreconnected_empty
    obtain ⟨x,hx⟩ := i.prop.1
    exact (slice_cell h (hx ▸ region_isCell hc x) ⟨w,hw,hy⟩).connected.2
  let e := (Fintype.equivFin I).symm
  have hcount : Fintype.card I ≤ countBound (n+q) D := by
    rw [fintypeCard_eq_ncard]
    exact (ncard_le_ncard (show I ⊆ range (region t) from fun _ h => h.1) (regions_finite t)).trans
      (encard_le_coe_iff_finite_ncard_le.mp (SharpLN.Delineation.region_count hb)).2
  refine ⟨_,hcount,U ∘ e,?_,fun i => hm (e i),fun i => hh (e i)⟩
  rw [← hu]
  exact e.surjective.iUnion_comp U

theorem cover_of_incidence {R : Set (RealSpace (n+q))} {a : RealSpace (n+q) → RealSpace n}
    (hR : Signs R D) (ha : Continuous a) (hi : InjOn a R) (he : a '' R = S)
    (hf : ∀ z ∈ R, f (a z) = initial z) : FiniteCover f S :=
  (bounded_of_incidence hR ha hi he hf).finite

/-- No differentiability assumption enters the finite cover.
A different list of rows may use a different cover. -/
theorem bounded_of_graph {p : RealSpace m → RealSpace n} (hp : Copy p)
    {g : RealSpace n → RealSpace m} (hg : Signs (mapGraph S g) D) :
    BoundedCover (p ∘ g) S (countBound (n+(n+m)) (D+2)) := by
  let L : RealSpace (n+(n+m)) → RealSpace n := initial
  let B : RealSpace (n+(n+m)) → RealSpace (n+m) := suffix
  let a z := initial (B z)
  let b z := suffix (B z)
  have hL : Copy L := Copy.left _ _
  have hB : Copy B := Copy.right _ _
  have hb : Copy b := (Copy.right n m).comp hB
  let R := B ⁻¹' mapGraph S g ∩ {z | L z = p (b z)}
  have hR : Signs R (D+2) := (Tests.pull hg hB).inter (Tests.copy_eq hL (hp.comp hb))
  have ha : Continuous a := continuous_pi fun _ => continuous_apply _
  have hm (z) (hz : z ∈ R) : a z ∈ S ∧ b z = g (a z) ∧ L z = p (g (a z)) :=
    ⟨hz.1.1,hz.1.2,hz.2.trans (congrArg p hz.1.2)⟩
  let w (x : RealSpace n) := Fin.append (p (g x)) (Fin.append x (g x))
  have hw (z) (hz : z ∈ R) : w (a z) = z := by
    unfold w
    rw [← (hm z hz).2.2,← (hm z hz).2.1]
    exact (congrArg (Fin.append (initial z)) (append_split (suffix z))).trans (append_split z)
  have hi : InjOn a R := fun x hx y hy hxy => (hw x hx).symm.trans ((congrArg w hxy).trans (hw y hy))
  have he : a '' R = S := by
    ext x
    constructor
    · rintro ⟨z,hz,rfl⟩; exact (hm z hz).1
    · intro hx
      refine ⟨w x,?_,?_⟩
      · simp only [R,mem_inter_iff,mem_preimage,mem_ofPred_eq,w,B,b,L,suffix_append,initial_append,
          mem_mapGraph,hx,and_self]
      · simp only [w,a,B,suffix_append,initial_append]
  exact bounded_of_incidence hR ha hi he (fun z hz => (hm z hz).2.2.symm)

theorem cover_of_graph {p : RealSpace m → RealSpace n} (hp : Copy p)
    {g : RealSpace n → RealSpace m} (hg : Signs (mapGraph S g) D) : FiniteCover (p ∘ g) S :=
  (bounded_of_graph hp hg).finite

end Area


end SharpPeriods.Cycles
