module

public import Mathlib.Topology.Connected.CardComponents
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# A real local coordinate on a Hausdorff space

On a connected component a real local coordinate is globally injective.
The proof uses overlaps of intervals. It avoids both an assumption of a
global curve parametrization and a classification of one-manifolds.
-/

@[expose] public section

namespace SharpLN.ExpCrossing

open Set Filter
open scoped Topology

set_option autoImplicit false

variable {X : Type*} [TopologicalSpace X] [T2Space X] {u : X → ℝ}

/-- An open connected region where the coordinate is injective. -/
structure Patch (u : X → ℝ) (A : Set X) : Prop where
  isOpen : IsOpen A
  preconnected : IsPreconnected A
  inj : InjOn u A

/-- Two overlapping patches form a patch. In the intersection of their
images, the two local inverses coincide on an open set. The disagreement
locus is open by separation in the source. The image overlap is an interval. -/
theorem Patch.union (hc : Continuous u) (ho : IsOpenMap u)
    {A B : Set X} (hA : Patch u A) (hB : Patch u B) (hne : (A ∩ B).Nonempty) :
    Patch u (A ∪ B) := by
  let O := u '' A ∩ u '' B
  let G := u '' (A ∩ B)
  let D := {r : ℝ | ∃ x ∈ A, ∃ y ∈ B, x ≠ y ∧ u x = r ∧ u y = r}
  have hconn : IsPreconnected O :=
    ((hA.preconnected.image u hc.continuousOn).ordConnected.inter
      (hB.preconnected.image u hc.continuousOn).ordConnected).isPreconnected
  have hG : IsOpen G := ho _ (hA.isOpen.inter hB.isOpen)
  have hD : IsOpen D := by
    rw [isOpen_iff_mem_nhds]
    rintro r ⟨x, hx, y, hy, hxy, hxr, hyr⟩
    obtain ⟨U, V, hu, hv, hxU, hyV, hsep⟩ := t2_separation hxy
    have hr : r ∈ u '' (A ∩ U) ∩ u '' (B ∩ V) :=
      ⟨⟨x, ⟨hx, hxU⟩, hxr⟩, ⟨y, ⟨hy, hyV⟩, hyr⟩⟩
    have hopen := (ho _ (hA.isOpen.inter hu)).inter (ho _ (hB.isOpen.inter hv))
    refine mem_of_superset (hopen.mem_nhds hr) ?_
    rintro t ⟨⟨a, ⟨ha, haU⟩, hat⟩, ⟨b, ⟨hb, hbV⟩, hbt⟩⟩
    exact ⟨a, ha, b, hb, fun he => disjoint_left.mp hsep (he ▸ haU) hbV, hat, hbt⟩
  have hgd : Disjoint G D := by
    apply disjoint_left.mpr
    rintro r ⟨z, ⟨ha, hb⟩, he⟩ ⟨x, hx, y, hy, hxy, hu, hv⟩
    exact hxy ((hA.inj hx ha (hu.trans he.symm)).trans (hB.inj hb hy (he.trans hv.symm)))
  have hcover : O ⊆ G ∪ D := by
    rintro r ⟨⟨x, hx, he⟩, ⟨y, hy, hf⟩⟩
    by_cases h : x = y
    · subst y; exact .inl ⟨x, ⟨hx, hy⟩, he⟩
    · exact .inr ⟨x, hx, y, hy, h, he, hf⟩
  have hint : (O ∩ G).Nonempty := by
    obtain ⟨x, hx, hy⟩ := hne
    exact ⟨u x, ⟨⟨x, hx, rfl⟩, ⟨x, hy, rfl⟩⟩, ⟨x, ⟨hx, hy⟩, rfl⟩⟩
  have agree := hconn.subset_left_of_subset_union hG hD hgd hcover hint
  have cross {x y : X} (hx : x ∈ A) (hy : y ∈ B) (he : u x = u y) : x = y := by
    obtain ⟨z, ⟨hz, hz'⟩, hzv⟩ := agree (show u x ∈ O from ⟨⟨x, hx, rfl⟩, ⟨y, hy, he.symm⟩⟩)
    exact (hA.inj hx hz hzv.symm).trans (hB.inj hz' hy (hzv.trans he))
  refine ⟨hA.isOpen.union hB.isOpen, IsPreconnected.union' hne hA.preconnected hB.preconnected, ?_⟩
  rintro x (hx | hx) y (hy | hy) he
  · exact hA.inj hx hy he
  · exact cross hx hy he
  · exact (cross hy hx he.symm).symm
  · exact hB.inj hx hy he

/-- Continue the coordinate across overlaps, throughout each component. -/
theorem injective_on_component (hc : Continuous u) (ho : IsOpenMap u)
    (hloc : ∀ x : X, ∃ A, x ∈ A ∧ Patch u A)
    {x y : X} (hy : y ∈ connectedComponent x) (he : u y = u x) : y = x := by
  let S := {y | ∃ A, x ∈ A ∧ y ∈ A ∧ Patch u A}
  have hs : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    rintro z ⟨A, hx, hz, ha⟩
    exact mem_of_superset (ha.isOpen.mem_nhds hz) fun _ ht => ⟨A, hx, ht, ha⟩
  have ht : IsOpen Sᶜ := by
    rw [isOpen_iff_mem_nhds]
    intro z hz
    obtain ⟨B, hb, hB⟩ := hloc z
    refine mem_of_superset (hB.isOpen.mem_nhds hb) ?_
    rintro t ht ⟨A, hx, ht', hA⟩
    exact hz ⟨A ∪ B, .inl hx, .inr hb, Patch.union hc ho hA hB ⟨t, ht', ht⟩⟩
  obtain ⟨B, hx, hb⟩ := hloc x
  have hxs : x ∈ S := ⟨B, hx, hx, hb⟩
  have hall : connectedComponent x ⊆ S :=
    isPreconnected_connectedComponent.subset_isClopen ⟨isOpen_compl_iff.mp ht, hs⟩
      ⟨x, mem_connectedComponent, hxs⟩
  obtain ⟨A, hx, hy, hA⟩ := hall hy
  exact hA.inj hy hx he

/-- Curve charts at each point with nonzero coordinate derivative. The
strict derivative is implied by continuous differentiability. -/
def Regular (u : X → ℝ) : Prop :=
  ∀ x : X, ∃ (e : OpenPartialHomeomorph ℝ X) (t : ℝ), t ∈ e.source ∧ e t = x ∧
    ∃ d : ℝ, d ≠ 0 ∧ HasStrictDerivAt (u ∘ e) d t

omit [T2Space X] in
theorem Regular.map_nhds (h : Regular u) (x : X) : map u (𝓝 x) = 𝓝 (u x) := by
  obtain ⟨e, t, ht, rfl, d, hd, hder⟩ := h x
  rw [← e.map_nhds_eq ht, Filter.map_map]
  exact hder.map_nhds_eq hd

omit [T2Space X] in
theorem Regular.patch (h : Regular u) (x : X) : ∃ A, x ∈ A ∧ Patch u A := by
  obtain ⟨e, t, ht, rfl, d, hd, hder⟩ := h x
  let v := hder.localInverse (u ∘ e) d t hd
  have hh : {s | v (u (e s)) = s} ∈ 𝓝 t := hder.eventually_left_inverse hd
  obtain ⟨a, b, hab, hs⟩ :=
    mem_nhds_iff_exists_Ioo_subset.mp (inter_mem (e.open_source.mem_nhds ht) hh)
  have hc : Ioo a b ⊆ e.source := hs.trans inter_subset_left
  refine ⟨e '' Ioo a b, ⟨t, hab, rfl⟩, e.isOpen_image_of_subset_source isOpen_Ioo hc,
    isPreconnected_Ioo.image e (e.continuousOn.mono hc), ?_⟩
  rintro _ ⟨s, hst, rfl⟩ _ ⟨r, hrt, rfl⟩ heq
  have Hs : v (u (e s)) = s := (hs hst).2
  have Hr : v (u (e r)) = r := (hs hrt).2
  exact congrArg e (Hs.symm.trans ((congrArg v heq).trans Hr))

theorem Regular.injective_component (h : Regular u) {x y : X}
    (hy : y ∈ connectedComponent x) (he : u y = u x) : y = x :=
  injective_on_component (continuous_iff_continuousAt.mpr fun t => (h.map_nhds t).le)
    (isOpenMap_iff_nhds_le.mpr fun t => (h.map_nhds t).ge) h.patch hy he

/-- Every fiber injects into the component set of the source. -/
theorem Regular.fiber_bound (h : Regular u) (t : ℝ) :
    {x | u x = t}.encard ≤ ENat.card (ConnectedComponents X) := by
  let f : {x // u x = t} → ConnectedComponents X := fun x => ConnectedComponents.mk x.val
  have hi : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    exact h.injective_component (ConnectedComponents.coe_eq_coe'.mp hab) (a.2.trans b.2.symm)
  exact ENat.card_le_card_of_injective hi

end SharpLN.ExpCrossing
