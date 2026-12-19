module

public import SharpLN.TableSelection
public import SharpLN.DefinableTables

@[expose] public section

/-!
# Selecting a wall with a cost independent of family size (§9.3)

The selection argument may use any one input between the
individual wall and the whole union of ordered walls. Such
an input need not contain the other walls in their entirety.
-/

namespace SharpLN.Presentation

open LN Filtration Set

set_option autoImplicit false

noncomputable section

variable {n k F D : ℕ} {B : Set (RealSpace n)} {W : Set (RealSpace (n+1))}
variable {f : Fin k → RealSpace n → ℝ}

def walls (B : Set (RealSpace n)) (f : Fin k → RealSpace n → ℝ) :=
  ⋃ i, sectionGraph B (f i)

/-- Each wall is a union of components of any intermediate
set. Other inputs used to find the wall cost nothing here. -/
theorem wall_selection (hc : ∀ i, ContinuousOn (f i) B)
    (hd : ∀ x ∈ B, Function.Injective (fun i => f i x))
    (i : Fin k) (hi : sectionGraph B (f i) ⊆ W) (hw : W ⊆ walls B f) :
    ComponentSelection W (sectionGraph B (f i)) := by
  let P (j : Fin k) : Set W := {z | z.val ∈ sectionGraph B (f j)}
  have hb (z : W) : Fin.init z.val ∈ B := by
    obtain ⟨j,hj⟩ := mem_iUnion.mp (hw z.property)
    exact hj.1
  have hp (j : Fin k) : IsClosed (P j) := by
    have he : P j = {z | z.val (Fin.last n) = f j (Fin.init z.val)} := by
      ext z; simp [P, sectionGraph, hb z]
    rw [he]
    exact isClosed_eq ((continuous_apply (Fin.last n)).comp continuous_subtype_val)
      ((hc j).comp_continuous (CellChart.init_cont.comp continuous_subtype_val) hb)
  let L := ⋃ j : {j // j ≠ i}, P j
  have hl : IsClosed L := isClosed_iUnion_of_finite fun j => hp j
  have hcov (y : W) : y ∈ P i ∪ L := by
    obtain ⟨j,hj⟩ := mem_iUnion.mp (hw y.property)
    by_cases he : j = i
    · subst j
      exact .inl hj
    · exact .inr (mem_iUnion_of_mem (⟨j,he⟩ : {j // j ≠ i}) hj)
  have hdis : Disjoint (P i) L := by
    refine Set.disjoint_left.mpr fun z hz hz' => ?_
    obtain ⟨j,hj⟩ := mem_iUnion.mp hz'
    exact j.property (hd _ (hb z) (hj.2.symm.trans hz.2))
  refine ⟨hi,fun y hy => ?_⟩
  rw [connectedComponentIn_eq_image (hi hy)]
  rintro _ ⟨z,hz,rfl⟩
  rcases hcov z with hh | hh
  · exact hh
  · obtain ⟨v,_,hv,hv'⟩ := isPreconnected_closed_iff.mp
      (show IsPreconnected (connectedComponent (⟨y,hi hy⟩ : W)) from isPreconnected_connectedComponent)
      (P i) L (hp i) hl (fun x _ => hcov x) ⟨_,mem_connectedComponent,hy⟩ ⟨z,hz,hh⟩
    exact (Set.disjoint_left.mp hdis hv hv').elim

theorem CoverBounds.wall {R : Blocks} {U V : ℕ → ℕ}
    (hb : CoverBounds (sources R) compress U V)
    (hc : ∀ i, SectionOn B (f i)) (hd : ∀ x ∈ B, StrictMono (fun i => f i x))
    (i : Fin k) (hi : sectionGraph B (f i) ⊆ W) (hw : W ⊆ walls B f)
    (h : table compress (sources R) (n+1) W F D) :
    definableTable R (n+1) (sectionGraph B (f i)) (selectionFormat U F)
      ((D+2)^selectionExponent V F) :=
  ⟨(hc i).2, hb.select h (wall_selection (fun j => (hc j).1)
    (fun x hx => (hd x hx).injective) i hi hw)⟩

end

end SharpLN.Presentation
