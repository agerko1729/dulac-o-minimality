module

public import DulacOmin.Edges
public import Hilbert16.Interior.Cuts
public import Hilbert16.Interior.Projections

@[expose] public section

/-!
# A uniform list of anchors

For §5 we cut at the endpoints of the
time preimages of the boundary arcs. We use the finite-gap and
one-dimensional projection machinery of Hilbert16. The common-cell
argument adapts
[`Subdivision.common_cell`](https://github.com/agerko1729/hilbert-16-uniform/blob/b415e7ba0ec3fc30b65fb2a4bc1564c7a0f9f2b2/Hilbert16/Geometry.lean)
to arbitrary disjoint open sets.
-/

noncomputable section

open Set Function Dulac Hilbert16.Projection Hilbert16.Geometry.Cuts

namespace DulacOmin.Cuts

variable {ι : Type} {C : ι → Set Plane} {m : ℕ} {D : Fin m → Set Plane}
  {V : Plane → Plane} {Z : Set Plane} {u : ℝ → Plane} {t : ℝ}

private theorem common_cell {A : Set Plane} (hA : IsConnected A)
    (ho : ∀ i, IsOpen (C i)) (hd : ∀ i j, i ≠ j → Disjoint (C i) (C j))
    (h : A ⊆ ⋃ j, C j) : ∃ i, A ⊆ C i := by
  obtain ⟨x, hx⟩ := hA.nonempty
  obtain ⟨i, hi⟩ := mem_iUnion.mp (h hx)
  let B := ⋃ j : {j // j ≠ i}, C j.val
  have hb : IsOpen B := isOpen_iUnion fun j => ho j.val
  have he : Disjoint (C i) B := disjoint_iUnion_right.mpr fun j => hd _ _ j.property.symm
  have hs : A ⊆ C i ∪ B := by
    intro y hy
    obtain ⟨j, hj⟩ := mem_iUnion.mp (h hy)
    by_cases he : j = i
    · exact Or.inl (he ▸ hj)
    exact Or.inr (mem_iUnion_of_mem ⟨j, he⟩ hj)
  exact ⟨i, hA.isPreconnected.subset_left_of_subset_union (ho i) hb he hs ⟨x, hx, hi⟩⟩

/-- Each gap in the list of at most twice as many cuts as edges lies
entirely in the tangent tests or entirely in one open cell. -/
theorem cuts (hu : RegularArc V u 0 t)
    (he : ∀ i, Edge V Z (D i)) (ho : ∀ j, IsOpen (C j))
    (hd : ∀ i j, i ≠ j → Disjoint (C i) (C j))
    (hc : ∀ s ∈ Icc 0 t, (∃ j, u s ∈ C j) ∨ ∃ i, u s ∈ D i) :
    ∃ S : Finset ℝ, S.card ≤ 2 * m ∧ ∀ k,
      let I := Ioo 0 t ∩ gap S k
      MapsTo u I Z ∨ ∃ j, MapsTo u I (C j) := by
  classical
  let W := fun i => times u 0 t (D i)
  let L := Finset.univ.image (fun i => sInf (W i))
  let R := Finset.univ.image (fun i => sSup (W i))
  let S := L ∪ R
  have hl : L.card ≤ m := Finset.card_image_le.trans_eq (by simp)
  have hr : R.card ≤ m := Finset.card_image_le.trans_eq (by simp)
  refine ⟨S, (Finset.card_union_le ..).trans (by omega), ?_⟩
  intro k
  let I := Ioo 0 t ∩ gap S k
  have hi : I.OrdConnected := ordConnected_Ioo.inter (connected_gap S k)
  have hsub : I ⊆ Icc 0 t := inter_subset_left.trans Ioo_subset_Icc_self
  have hj (s) (hs : s ∈ I) : s ∉ S := hs.2.1
  have hin (i) : {sInf (W i), sSup (W i)} ⊆ S := by
    intro s hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, by simp, rfl⟩)
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, by simp, rfl⟩)
  by_cases h : ∃ s ∈ I, ∃ i, u s ∈ D i
  · obtain ⟨s, hs, i, hm⟩ := h
    have hw : s ∈ W i := ⟨hsub hs, hm⟩
    rcases he i hu with h₁ | ⟨h₁, h₂⟩
    · have heq : W i = {s} := h₁.eq_singleton_of_mem hw
      exact (hj s hs (hin i (by simp [heq]))).elim
    have hsplit : Splits S (W i) := Splits.mono (interval h₁) (hin i)
    exact .inl fun y hy => h₂ ((hsplit hi hj s hs y hy).mp hw).2
  rcases I.eq_empty_or_nonempty with hi' | hi'
  · exact .inl fun s hx => (show s ∈ (∅ : Set ℝ) from hi' ▸ (show s ∈ I from hx)).elim
  have hcc : ContinuousOn u I := fun _ hx => (hu _ (hsub hx)).1.continuousAt.continuousWithinAt
  have hconn : IsConnected (u '' I) := (show IsConnected I from ⟨hi', hi.isPreconnected⟩).image _ hcc
  have hcov : u '' I ⊆ ⋃ j, C j := by
    rintro _ ⟨s, hs, rfl⟩
    exact mem_iUnion.mpr ((hc s (hsub hs)).resolve_right (fun hh => h ⟨s, hs, hh⟩))
  obtain ⟨j, hcell⟩ := common_cell hconn ho hd hcov
  exact .inr ⟨j, fun _ hx => hcell (mem_image_of_mem _ hx)⟩

theorem anchors (hu : RegularArc V u 0 t)
    (he : ∀ i, Edge V Z (D i)) (ho : ∀ j, IsOpen (C j))
    (hd : ∀ i j, i ≠ j → Disjoint (C i) (C j))
    (hc : ∀ s ∈ Icc 0 t, (∃ j, u s ∈ C j) ∨ ∃ i, u s ∈ D i) :
    ∃ (e : Fin (2*m+2) → Plane) (a : Fin (2*m+1) → Plane),
      ∀ s ∈ Icc 0 t, u s ∈ Z ∨ (∃ i, u s = e i) ∨
        ∃ i j, (V (a i)).1 ≠ 0 ∧ Tangency.SameLeaf V (C j) (a i) (u s) := by
  classical
  obtain ⟨S, hS, hg⟩ := cuts hu he ho hd hc
  let T := insert 0 (insert t S)
  have hT : T.card ≤ 2*m+2 :=
    (Finset.card_insert_le _ _).trans (by have := Finset.card_insert_le t S; omega)
  obtain ⟨p, hp⟩ := enumerate T hT
  let I := fun i : Fin (2*m+1) => Ioo 0 t ∩ gap S i.val
  have hchoose (i) : ∃ r, (I i).Nonempty → r ∈ I i := by
    by_cases h : (I i).Nonempty
    · obtain ⟨r, hr⟩ := h
      exact ⟨r, fun _ => hr⟩
    exact ⟨0, fun k => (h k).elim⟩
  choose r hr using hchoose
  refine ⟨u ∘ p, u ∘ r, ?_⟩
  intro s hs
  by_cases hs' : s ∈ T
  · obtain ⟨i, hi⟩ := hp s hs'
    exact .inr (.inl ⟨i, congrArg u hi.symm⟩)
  simp only [T, Finset.mem_insert, not_or] at hs'
  obtain ⟨i, hi⟩ := find S hS hs'.2.2
  have hm : s ∈ I i := ⟨⟨hs.1.lt_of_ne' hs'.1, hs.2.lt_of_ne hs'.2.1⟩, hi⟩
  rcases hg i.val with h | ⟨j, hj⟩
  · exact .inl (h hm)
  have hri := hr i ⟨s, hm⟩
  refine .inr (.inr ⟨i, j, (hu _ (Ioo_subset_Icc_self hri.1)).2, ?_⟩)
  have hI : (I i).OrdConnected := ordConnected_Ioo.inter (connected_gap S i.val)
  have hrun {x y} (hx : x ∈ I i) (hy : y ∈ I i) (hlt : x < y) :
      Surface.Runs V (C j) (u x) (u y) := by
    apply Cone.subarc hlt
    intro w hw
    have hh := hI.out hx hy hw
    exact ⟨(hu _ (Ioo_subset_Icc_self hh.1)).1, hj hh⟩
  rcases lt_trichotomy (r i) s with hh | hh | hh
  · exact .inr (.inl (hrun hri hm hh))
  · exact .inl (congrArg u hh)
  exact .inr (.inr (hrun hm hri hh))

end DulacOmin.Cuts
