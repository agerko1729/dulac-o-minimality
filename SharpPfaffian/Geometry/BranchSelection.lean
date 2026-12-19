module

public import SharpPfaffian.Geometry.FiberLabels

@[expose] public section

/-!
# Two cylindrical decompositions select the required branches

Decompose the open data and then the base of the family.
Self-incidences already detect the projection of each cell.
The selected union consists of at most one restriction for
each pair of cells of the two partitions.
-/

namespace SharpLN.Triangular

open LN Presentation Filtration Extension Set

set_option autoImplicit false

noncomputable section

variable {n p m k : ℕ} {G : Set (RealSpace p)} {E : Set (RealSpace n)}
  {g : RealSpace p → RealSpace n}

abbrev BranchTests (m : ℕ) := Option (Fin m × Fin m)

def branchTest (hp : p ≤ n) (G : Set (RealSpace p)) (C : Fin m → Set (RealSpace n)) :
    BranchTests m → Set (RealSpace p)
  | none => G
  | some (i,j) => incidence hp (C i) (C j)

def branchTests (hp : p ≤ n) (G : Set (RealSpace p)) (C : Fin m → Set (RealSpace n)) :=
  branchTest hp G C ∘ (Fintype.equivFin (BranchTests m)).symm

theorem branch_union (hp : p ≤ n) (he : E ⊆ front hp ⁻¹' G)
    (hg : ∀ x ∈ G, g x ∈ vertical (front hp) E x) (ho : IsOpen (selected (firstBlock hp) E g))
    (P : Partition (fun _ : Fin 1 => E) m) (Q : Partition (branchTests hp G P.part) k) :
    ∃ s : Finset (Fin m × Fin k), selected (firstBlock hp) E g =
      ⋃ a ∈ s, P.part a.1 ∩ front hp ⁻¹' Q.part a.2 := by
  classical
  let I := {i : Fin m // P.part i ⊆ E}
  let C (i : I) := P.part i.val
  have hE : E = ⋃ i, C i := by
    refine Subset.antisymm ?_ (iUnion_subset fun i => i.property)
    intro z hz
    obtain ⟨i,hi⟩ := P.covers z
    have hu : P.part i ⊆ E := (P.compatible i 0).resolve_right fun hd => Set.disjoint_left.mp hd hi hz
    exact mem_iUnion_of_mem (⟨i,hu⟩ : I) hi
  let Z := selected (firstBlock hp) E g
  let A (a : Fin m × Fin k) := P.part a.1 ∩ front hp ⁻¹' Q.part a.2
  let s := Finset.univ.filter fun a => A a ⊆ Z
  have htest (j : Fin k) (a : BranchTests m) :
      Q.part j ⊆ branchTest hp G P.part a ∨ Disjoint (Q.part j) (branchTest hp G P.part a) := by
    simpa only [branchTests,Function.comp_apply,Equiv.symm_apply_apply] using
      Q.compatible j ((Fintype.equivFin _) a)
  have hinc (j : Fin k) (x) (hx : x ∈ Q.part j) (y) (hy : y ∈ Q.part j) (i i' : I)
      (h : x ∈ incidence hp (C i) (C i')) : y ∈ incidence hp (C i) (C i') := by
    rcases htest j (some (i.val,i'.val)) with h' | h'
    · exact h' hy
    · exact (Set.disjoint_left.mp h' hx h).elim
  refine ⟨s,Subset.antisymm ?_ (iUnion₂_subset fun _ ht => (Finset.mem_filter.mp ht).2)⟩
  intro z hz
  have hz' := selected_sub _ _ _ hz
  obtain ⟨i,hi⟩ := mem_iUnion.mp (hE ▸ hz')
  obtain ⟨j,hj⟩ := Q.covers (front hp z)
  have hG : Q.part j ⊆ G := (htest j none).resolve_right fun hd => Set.disjoint_left.mp hd hj (he hz')
  have hy := fiber_labels hp (fun i : I => P.cell i.val) hE (Q.connected j)
    (fun x hx => hg x (hG hx)) ho (hinc j) i
  have hh : A (i.val,j) ⊆ Z := hy.resolve_right fun hd => Set.disjoint_left.mp hd ⟨hi,hj⟩ hz
  have hs : (i.val,j) ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩
  exact mem_iUnion₂_of_mem hs ⟨hi,hj⟩

end
end SharpLN.Triangular
