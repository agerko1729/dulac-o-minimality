module

public import SharpLN.VerticalCells
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

/-!
# Labels of sections and bands (§9.3)

The inputs may be neither open nor closed. Excluding both
sides of the relative boundary on a connected section makes
its label constant. On a band containing no fiber boundary,
membership agrees with the right-hand label of its lower wall.
-/

namespace SharpLN.Presentation

open LN Filtration Set

set_option autoImplicit false

noncomputable section

variable {T : Type*} [TopologicalSpace T] {n : ℕ}

/-- The relative boundary inside a support, computed using
closures in the ambient space. -/
def relBoundary (W S : Set T) := W ∩ (closure (W ∩ S) ∩ closure (W \ S))

theorem constant_label {W S V : Set T} (hc : IsPreconnected V) (hw : V ⊆ W)
    (hb : Disjoint V (relBoundary W S)) : V ⊆ S ∨ Disjoint V S := by
  by_cases hd : Disjoint V S
  · exact .inr hd
  left
  intro x hx
  by_contra hn
  obtain ⟨y, hy, hy'⟩ := Set.not_disjoint_iff.mp hd
  have hs : V ⊆ closure (W ∩ S) ∪ closure (W \ S) := by
    intro z hz
    by_cases h : z ∈ S
    · exact .inl (subset_closure ⟨hw hz, h⟩)
    · exact .inr (subset_closure ⟨hw hz, h⟩)
  obtain ⟨z,hz,hz'⟩ := isPreconnected_closed_iff.mp hc _ _
    isClosed_closure isClosed_closure hs
    ⟨y, hy, subset_closure ⟨hw hy, hy'⟩⟩ ⟨x, hx, subset_closure ⟨hw hx, hn⟩⟩
  exact Set.disjoint_left.mp hb hz ⟨hw hz, hz'⟩

def fiber (X : Set (RealSpace (n+1))) (x : RealSpace n) : Set ℝ :=
  {t | Fin.snoc x t ∈ X}

def boundaryHeights (X : Set (RealSpace (n+1))) : Set (RealSpace (n+1)) :=
  {y | y (Fin.last n) ∈ frontier (fiber X (Fin.init y))}

def rightLabel (X : Set (RealSpace (n+1))) : Set (RealSpace (n+1)) :=
  {y | ∃ t, y (Fin.last n) < t ∧ Ioo (y (Fin.last n)) t ⊆ fiber X (Fin.init y)}

private theorem interval_label {A : Set ℝ} {l u t : ℝ} (h : t ∈ Ioo l u)
    (he : Disjoint (Ioo l u) (frontier A)) :
    t ∈ A ↔ ∃ v, l < v ∧ Ioo l v ⊆ A := by
  have hr : relBoundary univ A = frontier A := by
    simp [relBoundary, frontier_eq_closure_inter_closure, compl_eq_univ_sdiff]
  rw [← hr] at he
  rcases constant_label isPreconnected_Ioo (subset_univ _) he with ha | ha
  · exact iff_of_true (ha h) ⟨u, h.1.trans h.2, ha⟩
  · refine iff_of_false (Set.disjoint_left.mp ha h) ?_
    rintro ⟨v, hv, hs⟩
    obtain ⟨z, hz, hz'⟩ := exists_between (lt_min h.1 hv)
    exact Set.disjoint_left.mp ha ⟨hz, (hz'.trans_le (min_le_left _ _)).trans h.2⟩
      (hs ⟨hz, hz'.trans_le (min_le_right _ _)⟩)

variable {B : Set (RealSpace n)} {f g : RealSpace n → ℝ} {X : Set (RealSpace (n+1))}

theorem band_label {y : RealSpace (n+1)} (hy : y ∈ band B (some f) (some g))
    (h : Disjoint (band B (some f) (some g)) (boundaryHeights X)) :
    y ∈ X ↔ Fin.snoc (Fin.init y) (f (Fin.init y)) ∈ rightLabel X := by
  let x := Fin.init y
  have ht : y (Fin.last n) ∈ Ioo (f x) (g x) := ⟨hy.2.1 f rfl, hy.2.2 g rfl⟩
  have hd : Disjoint (Ioo (f x) (g x)) (frontier (fiber X x)) := by
    apply Set.disjoint_left.mpr
    intro t ht hf
    have hx : x ∈ B := hy.1
    have hh : Fin.snoc x t ∈ band B (some f) (some g) := by simp [band, hx, ht.1, ht.2]
    exact Set.disjoint_left.mp h hh (by simpa [boundaryHeights] using hf)
  simpa only [fiber, x, rightLabel, mem_ofPred_eq, Fin.init_snoc, Fin.snoc_last, Fin.snoc_init_self]
    using interval_label ht hd

/-- A single label test on the lower section suffices. -/
theorem compatible_band_of_label
    (h : Disjoint (band B (some f) (some g)) (boundaryHeights X))
    (hl : sectionGraph B f ⊆ rightLabel X ∨ Disjoint (sectionGraph B f) (rightLabel X)) :
    band B (some f) (some g) ⊆ X ∨ Disjoint (band B (some f) (some g)) X := by
  have hh (y : RealSpace (n+1)) (hy : y ∈ band B (some f) (some g)) :
      Fin.snoc (Fin.init y) (f (Fin.init y)) ∈ sectionGraph B f := by simp [sectionGraph, hy.1]
  rcases hl with hl | hl
  · exact .inl (fun y hy => (band_label hy h).mpr (hl (hh y hy)))
  · exact .inr (Set.disjoint_left.mpr fun y hy hy' => Set.disjoint_left.mp hl
      (hh y hy) ((band_label hy h).mp hy'))

end

end SharpLN.Presentation
