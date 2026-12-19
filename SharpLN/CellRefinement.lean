module

public import SharpLN.VerticalCells

@[expose] public section

/-!
# Common cylindrical refinement (§9.3)

Start with pieces individually given by a section or an open band
above their projections. A decomposition of the base compatible with
all these projections gives one cylindrical decomposition at all
levels. The new count is at most the product of the two old counts.
Each new piece uses just one old piece and one new base cell.
-/

namespace SharpLN.Filtration

open LN Set

set_option autoImplicit false

noncomputable section

variable {n N M L : ℕ} {X : Fin N → Set (RealSpace (n+1))}

/-- An individually vertical partition, without any requirement
on compatibility of lower-dimensional projections. -/
structure VerticalPartition (X : Fin N → Set (RealSpace (n+1))) (M : ℕ) where
  part : Fin M → Set (RealSpace (n+1))
  above : ∀ i, Above (Fin.init '' part i) (part i)
  covers : ∀ x, ∃ i, x ∈ part i
  separate : ∀ i j, i ≠ j → Disjoint (part i) (part j)
  compatible : ∀ i j, part i ⊆ X j ∨ Disjoint (part i) (X j)

namespace VerticalPartition

def bases (P : VerticalPartition X M) (i : Fin M) : Set (RealSpace n) := Fin.init '' P.part i

private theorem front_image {k : ℕ} (h : k ≤ n) (h' : k ≤ n+1) (S : Set (RealSpace (n+1))) :
    front h' '' S = front h '' (Fin.init '' S) := by
  rw [image_image]
  rfl

theorem refine (P : VerticalPartition X M) (Q : Decomposition P.bases L)
    (hdef : ∀ i, Definable (Q.part i)) :
    ∃ m ≤ M*L, ∃ C : Decomposition X m, ∀ i, ∃ j k, C.part i = P.part j ∩ Fin.init ⁻¹' Q.part k := by
  classical
  let I := {p : Fin M × Fin L // Q.part p.2 ⊆ P.bases p.1}
  let m := Fintype.card I
  have hm : m ≤ M*L := by
    simpa using Fintype.card_le_of_injective (fun x : I => x.val) Subtype.val_injective
  let e : Fin m ≃ I := (Fintype.equivFin I).symm
  let a (i : Fin m) := (e i).val.1
  let b (i : Fin m) := (e i).val.2
  let p (i : Fin m) := P.part (a i) ∩ Fin.init ⁻¹' Q.part (b i)
  have ha (i : Fin m) : Above (Q.part (b i)) (p i) :=
    (P.above (a i)).restrict (e i).property (hdef _)
  have hc (i : Fin m) : IsCell (p i) := (ha i).cell (Q.cell _)
  have hcover (x : RealSpace (n+1)) : ∃ i, x ∈ p i := by
    obtain ⟨j, hj⟩ := P.covers x
    obtain ⟨k, hk⟩ := Q.covers (Fin.init x)
    have hh : Q.part k ⊆ P.bases j := (Q.compatible k j).resolve_right
      (fun he => Set.disjoint_left.mp he hk (mem_image_of_mem _ hj))
    let v : I := ⟨(j,k), hh⟩
    refine ⟨e.symm v, ?_⟩
    simpa only [p, a, b, e.apply_symm_apply, v, mem_inter_iff, mem_preimage] using And.intro hj hk
  have hsep (i j : Fin m) (hne : i ≠ j) : Disjoint (p i) (p j) := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    by_cases ha : a i = a j
    · by_cases hb : b i = b j
      · exact hne (e.injective (Subtype.ext (Prod.ext ha hb)))
      · exact Set.disjoint_left.mp (Q.separate _ _ hb) hx.2 hy.2
    · exact Set.disjoint_left.mp (P.separate _ _ ha) hx.1 hy.1
  have hcy (k : ℕ) (h : k ≤ n+1) (i j : Fin m) :
      front h '' p i = front h '' p j ∨ Disjoint (front h '' p i) (front h '' p j) := by
    rcases (show k ≤ n ∨ k = n+1 by omega) with hk | rfl
    · rw [front_image hk h, front_image hk h, (ha i).projection, (ha j).projection]
      exact Q.cylindrical k hk (b i) (b j)
    · have he : front h = id := rfl
      rw [he, image_id, image_id]
      by_cases hij : i = j
      · exact Or.inl (congrArg p hij)
      · exact Or.inr (hsep i j hij)
  have hcompat (i : Fin m) (j : Fin N) : p i ⊆ X j ∨ Disjoint (p i) (X j) := by
    rcases P.compatible (a i) j with hs | hd
    · exact .inl (inter_subset_left.trans hs)
    · exact .inr (hd.mono_left inter_subset_left)
  exact ⟨m, hm, ⟨p, hc, fun i => (hc i).connected, hcover, hsep, hcy, hcompat⟩,
    fun i => ⟨a i, b i, rfl⟩⟩

/-- Exact sharp costs of a final common refinement. -/
theorem refine_cost {A : Assignment} {F D G d : ℕ} (P : VerticalPartition X M)
    (Q : Decomposition P.bases L) (hdef : ∀ i, Definable (Q.part i))
    (hp : ∀ i, Cost A (n+1) (P.part i) F D) (hq : ∀ i, Cost A n (Q.part i) G d) :
    ∃ m ≤ M*L, ∃ C : Decomposition X m, ∀ i, Cost A (n+1) (C.part i) (max F (G+1)) (D+d) := by
  obtain ⟨m, hm, C, hC⟩ := P.refine Q hdef
  refine ⟨m, hm, C, ?_⟩
  intro i
  obtain ⟨j, k, he⟩ := hC i
  rw [he]
  exact (hp j).inter (hq k).last

end VerticalPartition

end

end SharpLN.Filtration
