module

public import SharpPfaffian.Extension.Shapes
import all SharpLN.VerticalCells

@[expose] public section

/-!
# Connected fibers and continuous sections of a cell

Keep any initial block of coordinates fixed. Above a
connected subset of that projection the cell stays
connected and admits a continuous right inverse.
-/

namespace SharpLN.Triangular

open LN Filtration Presentation Extension Set

set_option autoImplicit false

noncomputable section

variable {n p : ℕ}

/-- The slice is kept in the ambient coordinates. -/
def vertical {X Y : Type*} (π : X → Y) (S : Set X) (y : Y) := S ∩ π ⁻¹' {y}

theorem cell_front {X : Set (RealSpace n)} (h : CellShape X) (hp : p ≤ n) {B : Set (RealSpace p)}
    (hs : B ⊆ front hp '' X) (hc : IsConnected B) :
    IsConnected (X ∩ front hp ⁻¹' B) ∧
      ∃ f : RealSpace p → RealSpace n, ContinuousOn f B ∧ ∀ x ∈ B, f x ∈ X ∧ front hp (f x) = x := by
  induction n, hp using Nat.le_induction with
  | base =>
    have he : front (le_refl p) = id := rfl
    rw [he,image_id] at hs
    rw [he,preimage_id,inter_eq_right.mpr hs]
    exact ⟨hc,id,continuousOn_id,fun x hx => ⟨hs hx,rfl⟩⟩
  | succ n hn ih =>
    obtain ⟨ha,hl⟩ := split_cell h
    let A := Fin.init '' X
    let C := A ∩ front hn ⁻¹' B
    have hb : B ⊆ front hn '' A := by unfold A; rw [image_image]; exact hs
    obtain ⟨hg,t,ht,ht'⟩ := ih ha hb
    have he : X ∩ front (Nat.le_succ_of_le hn) ⁻¹' B = X ∩ Fin.init ⁻¹' C := by
      ext z
      exact and_congr_right fun hz => ⟨fun hu => ⟨mem_image_of_mem _ hz,hu⟩,fun hu => hu.2⟩
    rw [he]
    refine ⟨(hl.restrict inter_subset_left).connected hg,?_⟩
    obtain ⟨g,hg,hg'⟩ := hl.exists_section
    let s (y : RealSpace n) : RealSpace (n+1) := Fin.snoc y (g y)
    have hh : ContinuousOn s A := snoc_continuousOn hg
    refine ⟨s ∘ t,hh.comp ht (fun _ hx => (ht' _ hx).1),fun x hx => ?_⟩
    refine ⟨hg' _ (ht' x hx).1,?_⟩
    change front hn (Fin.init (Fin.snoc (t x) (g (t x)) : RealSpace (n+1))) = x
    rw [Fin.init_snoc]
    exact (ht' x hx).2

theorem cell_vertical {X : Set (RealSpace n)} (h : CellShape X) (hp : p ≤ n) (x : RealSpace p) :
    IsPreconnected (vertical (front hp) X x) := by
  by_cases hx : x ∈ front hp '' X
  · exact (cell_front h hp (singleton_subset_iff.mpr hx) isConnected_singleton).1.2
  · have he : vertical (front hp) X x = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun z hz => hx ⟨z,hz.1,hz.2⟩
    rw [he]; exact isPreconnected_empty

end
end SharpLN.Triangular
