module

public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.Topology.Separation.Hausdorff
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Proper maps with inverse branches along faces

Each inverse branch has a specified side, including its face.
The finite fiber over the center indexes the branches over
every sufficiently close target. No regularity of other
fibers is assumed.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN.FiberDescent.Degree

open Set Filter
open scoped Topology

noncomputable section

variable {X Y A : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {f : X → Y} {w : X → A} {x : X} {y : Y}

structure Branch (f : X → Y) (x : X) where
  side : Set Y
  inv : Y → X
  tendsto : Tendsto inv (𝓝[side] (f x)) (𝓝 x)
  right : ∀ᶠ z in 𝓝[side] (f x), f (inv z) = z
  left : ∀ᶠ u in 𝓝 x, f u ∈ side ∧ inv (f u) = u

def count [AddCommMonoid A] (f : X → Y) (w : X → A) (y : Y) : A := by
  classical
  exact if h : (f ⁻¹' {y}).Finite then ∑ u ∈ h.toFinset, w u else 0

structure Boxes (f : X → Y) (w : X → A) (y : Y)
    (c : (x : f ⁻¹' {y}) → Branch f x.val) where
  U : (f ⁻¹' {y}) → Set X
  openU : ∀ x, IsOpen (U x)
  center : ∀ x, x.val ∈ U x
  disjoint : ∀ {x z}, x ≠ z → Disjoint (U x) (U z)
  left : ∀ x u, u ∈ U x → f u ∈ (c x).side ∧ (c x).inv (f u) = u ∧ w u = w x.val

variable (hf : IsProperMap f) (c : (x : f ⁻¹' {y}) → Branch f x.val)

include hf c in
theorem finite : (f ⁻¹' {y}).Finite := by
  refine (hf.isCompact_preimage isCompact_singleton).finite (isDiscrete_iff_forall_mem_exists_isOpen.mpr ?_)
  intro x hx
  let t := c ⟨x,hx⟩
  obtain ⟨U,hU,ho,hm⟩ := mem_nhds_iff.mp t.left
  refine ⟨U,ho,subset_antisymm ?_ (singleton_subset_iff.mpr ⟨hm,hx⟩)⟩
  intro z hz
  exact (hU hz.1).2.symm.trans ((congrArg t.inv (hz.2.trans hx.symm)).trans (hU hm).2)

include hf in
theorem boxes [T2Space X] (hw : ∀ x, f x = y → ∀ᶠ u in 𝓝 x, w u = w x) :
    Nonempty (Boxes f w y c) := by
  obtain ⟨U,hU,hd⟩ := (finite hf c).t2_separation
  have h (x : f ⁻¹' {y}) : ∀ᶠ u in 𝓝 x.val, u ∈ U x.val ∧
      f u ∈ (c x).side ∧ (c x).inv (f u) = u ∧ w u = w x.val := by
    filter_upwards [(hU _).2.mem_nhds (hU _).1,(c x).left,hw _ x.prop] with u hu hv hw
    exact ⟨hu,hv.1,hv.2,hw⟩
  choose V hV ho hc using fun x => mem_nhds_iff.mp (h x)
  exact ⟨⟨V,ho,hc,fun {x z} he => (hd x.prop z.prop (Subtype.val_injective.ne he)).mono
    (fun _ hu => (hV x hu).1) (fun _ hu => (hV z hu).1),fun x u hu => (hV x hu).2⟩⟩

include hf in
theorem Boxes.near (b : Boxes f w y c) :
    ∀ᶠ z in 𝓝 y, (∀ u, f u = z → ∃ x, u ∈ b.U x) ∧
      ∀ x, z ∈ (c x).side → (c x).inv z ∈ b.U x ∧ f ((c x).inv z) = z := by
  let _ := (finite hf c).to_subtype
  let U := ⋃ x, b.U x
  have hy : y ∉ f '' Uᶜ := by
    rintro ⟨u,hu,he⟩
    exact hu (mem_iUnion_of_mem ⟨u,he⟩ (b.center _))
  have h₁ := (hf.isClosedMap _ (isOpen_iUnion b.openU).isClosed_compl).isOpen_compl.mem_nhds hy
  have h₂ (x) : ∀ᶠ z in 𝓝 y, z ∈ (c x).side → (c x).inv z ∈ b.U x ∧ f ((c x).inv z) = z := by
    have h := ((c x).tendsto.eventually ((b.openU x).mem_nhds (b.center x))).and (c x).right
    rw [show f x.val = y from x.prop, eventually_nhdsWithin_iff] at h
    exact h
  filter_upwards [h₁,eventually_all.mpr h₂] with z hz hzy
  refine ⟨fun u hu => mem_iUnion.mp ?_,hzy⟩
  exact Classical.byContradiction fun hn => hz ⟨u,hn,hu⟩

open Classical in
include hf in
theorem counting [AddCommMonoid A] [T2Space X] [Fintype (f ⁻¹' {y})]
    (hw : ∀ x, f x = y → ∀ᶠ u in 𝓝 x, w u = w x) :
    ∀ᶠ z in 𝓝 y, (f ⁻¹' {z}).Finite ∧
      count f w z = ∑ x : f ⁻¹' {y}, if z ∈ (c x).side then w x.val else 0 := by
  classical
  obtain ⟨b⟩ := boxes hf c hw
  filter_upwards [Boxes.near hf c b] with z hz
  let s := Finset.univ.filter (fun x => z ∈ (c x).side)
  let u := fun x => (c x).inv z
  have hu (x) (hx : x ∈ s) : u x ∈ b.U x ∧ f (u x) = z :=
    hz.2 x (Finset.mem_filter.mp hx).2
  have he : f ⁻¹' {z} = (s.image u : Set X) := by
    ext v
    constructor
    · intro hv
      obtain ⟨x,hx⟩ := hz.1 v hv
      obtain ⟨hcx,he,_⟩ := b.left _ _ hx
      rw [show f v = z from hv] at hcx he
      exact Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hcx⟩,he⟩
    · intro hv
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hv
      exact (hu x hx).2
  have hi : InjOn u s := by
    intro x hx y hy he
    by_contra hn
    exact Set.disjoint_left.mp (b.disjoint hn) (hu x hx).1 (he.symm ▸ (hu y hy).1)
  have ht : (f ⁻¹' {z}).Finite := he.symm ▸ (s.image u).finite_toSet
  refine ⟨ht,?_⟩
  have hfin : ht.toFinset = s.image u := Finset.coe_injective (ht.coe_toFinset.trans he)
  rw [count,dite_eq_left ht,hfin,Finset.sum_image hi,← Finset.sum_filter]
  exact Finset.sum_congr rfl (fun x hx => (b.left _ _ (hu x hx).1).2.2)

end

end SharpLN.FiberDescent.Degree
