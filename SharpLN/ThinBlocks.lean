module

public import SharpLN.VerticalBlocks
public import SharpLN.CellLifting
public import SharpLN.CoordinateImages
public import SharpLN.CellFrontier

@[expose] public section

/-!
# Vertical partitions over a thin base cell (§9.3)

Take a chart retaining fewer than all the coordinates.
Project the inputs above the cell, decompose in lower
arity, then pull back to the original cylinder. Empty
intersections are harmless in these vertical blocks.
-/

namespace SharpLN.Presentation

open LN Filtration Set

set_option autoImplicit false

noncomputable section

variable {n N k m F D G d : ℕ} {A : Assignment} {B : Set (RealSpace n)}
variable {X : Fin N → Set (RealSpace (n+1))}

theorem thin_chart (hb : IsCell B) (ho : ¬ IsOpen B) : ∃ k < n, Nonempty (CellChart B k) := by
  obtain ⟨k,hk,⟨c⟩⟩ := cell_chart hb
  refine ⟨k,lt_of_le_of_ne hk ?_,⟨c⟩⟩
  intro h
  subst k
  exact ho (c.open_of_surjective (Finite.surjective_of_injective c.index.injective))

namespace CellChart

variable (c : CellChart B k)

def projected (X : Fin N → Set (RealSpace (n+1))) (i : Fin N) : Set (RealSpace (k+1)) :=
  project c.extendIndex '' onBase B (X i)

theorem projected_cost (hB : Cost A n B F D) (hn : n+1 ≤ F)
    (h : ∀ i, Cost A (n+1) (X i) F D) (i : Fin N) :
    Cost A (k+1) (c.projected X i) (F+k+2) (2*D+2) :=
  (Formula.image_cost (hB.last.inter (h i)) (by omega) c.extendIndex).enlarge (by omega) (by omega)

theorem extendIndex_inj : InjOn (project c.extendIndex) (Fin.init ⁻¹' B) := by
  intro x hx y hy he
  rw [c.extendIndex_eq,c.extendIndex_eq] at he
  have h₁ := congrArg Fin.init he
  have h₂ := congrFun he (Fin.last k)
  simp only [Fin.init_snoc] at h₁
  simp only [Fin.snoc_last] at h₂
  have heq : Fin.init x = Fin.init y := by
    rw [← c.recover _ hx, h₁, c.recover _ hy]
  calc
    _ = Fin.snoc (Fin.init x) (x (Fin.last n)) := (Fin.snoc_init_self _).symm
    _ = y := by rw [heq,h₂,Fin.snoc_init_self]

theorem projected_iff (i : Fin N) {z : RealSpace (n+1)} (hz : Fin.init z ∈ B) :
    project c.extendIndex z ∈ c.projected X i ↔ z ∈ X i := by
  constructor
  · rintro ⟨y,⟨hy,hy'⟩,he⟩
    exact c.extendIndex_inj hy hz he ▸ hy'
  · exact fun h => ⟨z,⟨hz,h⟩,rfl⟩

theorem block_of_chart (Q : Decomposition (c.projected X) m)
    (hb : Definable B) (hB : Cost A n B F D) (hk : k+1 ≤ G)
    (hc : ∀ i, Cost A (k+1) (Q.part i) G d) :
    ∃ P : VerticalBlock X B m, ∀ j, Cost A (n+1) (P.part j) (max (F+1) (G+n+1)) (D+d+2) := by
  let p i := c.liftAbove B (Q.part i)
  have ha (i) : Above (Fin.init '' p i) (p i) := by
    let T := Fin.init '' Q.part i
    let H := c.lift T
    obtain ⟨ht,ht'⟩ := split_cell (Q.cell i)
    have hh : Definable H := by
      obtain ⟨_,_,hv⟩ := hb
      obtain ⟨_,_,hu⟩ := ht.definable
      exact ⟨_,_,c.lift_cost hv (lnExp_arity hu) hu⟩
    have he : p i = c.liftAbove H (Q.part i) := by
      ext z
      constructor
      · rintro ⟨hz,hh⟩
        have he := ht'.base hh
        rw [c.extendIndex_eq,Fin.init_snoc] at he
        exact ⟨⟨hz,he⟩,hh⟩
      · exact fun h => ⟨h.1.1,h.2⟩
    have hshape := c.above_pull hh (fun _ hz => hz.2) ht'
    rw [he,hshape.projection]
    exact hshape
  have hcover (z : RealSpace (n+1)) (hz : Fin.init z ∈ B) : ∃ i, z ∈ p i := by
    obtain ⟨i,hi⟩ := Q.covers (project c.extendIndex z)
    exact ⟨i,hz,hi⟩
  have hsep i j (hne : i ≠ j) : Disjoint (p i) (p j) :=
    Set.disjoint_left.mpr fun _ hi hj => Set.disjoint_left.mp (Q.separate i j hne) hi.2 hj.2
  have hcompat i j : p i ⊆ X j ∨ Disjoint (p i) (X j) := by
    rcases Q.compatible i j with hh | hh
    · exact .inl fun _ hi => (c.projected_iff j hi.1).mp (hh hi.2)
    · exact .inr (Set.disjoint_left.mpr fun _ hi hj =>
        Set.disjoint_left.mp hh hi.2 ((c.projected_iff j hi.1).mpr hj))
  refine ⟨⟨p,fun _ _ hi => hi.1,ha,hcover,hsep,hcompat⟩,fun j => ?_⟩
  exact (hB.last.inter (Formula.pullback (hc j) hk (fun i => .inl (c.extendIndex i)))).enlarge
    (by omega) (by omega)

end CellChart

end

end SharpLN.Presentation
