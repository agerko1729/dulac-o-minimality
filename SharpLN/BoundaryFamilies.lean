module

public import SharpLN.VerticalBlocks
public import SharpLN.WindowCosts
public import SharpLN.FiniteHeights

@[expose] public section

/-!
# Height families for a vertical decomposition (§9.3)

Attach the constant section at zero to each family of
boundary heights. Both infinite sectors then have a
finite endpoint. Four tests per input record its own
boundary, membership, and the two one-sided germs.
-/

namespace SharpLN.Presentation

open LN Filtration HeightTest Set

set_option autoImplicit false

noncomputable section

variable {n N k F D : ℕ} {A : Assignment} {B : Set (RealSpace n)}
variable {X : Fin N → Set (RealSpace (n+1))}

def withZero (W : Set (RealSpace (n+1))) : Set (RealSpace (n+1)) :=
  boundaryHeights W ∪ {z | z (Fin.last n) = 0}

def labels (X : Fin N → Set (RealSpace (n+1))) : Fin N × Bool × Bool → Set (RealSpace (n+1))
  | (j,false,false) => withZero (X j)
  | (j,false,true) => X j
  | (j,true,false) => leftLabel (X j)
  | (j,true,true) => rightLabel (X j)

theorem labels_cost (hn : n+1 ≤ F) (h : ∀ j, Cost A (n+1) (X j) F D) (q) :
    Cost A (n+1) (labels X q) (F+n+4) (6*D+45) := by
  have hz : Cost A (n+1) {z | z (Fin.last n) = 0} (n+1) 1 := by
    simpa [zeros] using (Cost.poly (A := A) (MvPolynomial.X (Fin.last n) : MvPolynomial (Fin (n+1)) ℝ))
  obtain ⟨j,b,c⟩ := q
  cases b <;> cases c
  · exact ((boundaryHeights_cost hn (h j)).union hz).enlarge (by omega) (by omega)
  · exact (h j).enlarge (by omega) (by omega)
  · exact (leftLabel_cost hn (h j)).enlarge (by omega) (by omega)
  · exact (rightLabel_cost hn (h j)).enlarge (by omega) (by omega)

theorem withZero_finite {e : ℕ → ℕ}
    (hb : ∀ (Y : Set (RealSpace 1)) (F D : ℕ), Cost A 1 Y F D → b₀ Y ≤ (↑((D+2)^e F) : ℕ∞))
    (hn : n+1 ≤ F) (h : ∀ j, Cost A (n+1) (X j) F D) :
    ∃ s : Fin N → RealSpace n → Finset ℝ, ∀ j x, (s j x).card ≤ 4*(D+4)^e (F+1)+1 ∧
      fiber (withZero (X j)) x = s j x := by
  classical
  choose s hs using fun j => finite_boundary hb hn (h j)
  refine ⟨fun j x => insert 0 (s j x),fun j x => ⟨?_,?_⟩⟩
  · exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (hs j x).1 1)
  · ext t
    have he : Fin.snoc x t ∈ boundaryHeights (X j) ↔ t ∈ s j x := Set.ext_iff.mp (hs j x).2 t
    simp [fiber,withZero,he,or_comm]

theorem labeled_block {f : Fin k → RealSpace n → ℝ} (hN : 0 < N) (hne : B.Nonempty)
    (ho : ∀ x ∈ B, StrictMono (fun i => f i x)) (hs : ∀ i, SectionOn B (f i))
    (hw : walls B f = ⋃ j, onBase B (withZero (X j)))
    (hl : ∀ i T, T ∈ range (labels X) → sectionGraph B (f i) ⊆ T ∨ Disjoint (sectionGraph B (f i)) T)
    (hn : n+1 ≤ F) (hB : Cost A n B F D)
    (hf : ∀ i, Cost A (n+1) (sectionGraph B (f i)) F D) :
    ∃ P : VerticalBlock X B (2*k+1), ∀ i, Cost A (n+1) (P.part i) (F+n+3) (2*(D+5)) := by
  have hk : 0 < k := by
    obtain ⟨x,hx⟩ := hne
    have hh : Fin.snoc x 0 ∈ walls B f := by
      rw [hw]
      apply mem_iUnion_of_mem (⟨0,hN⟩ : Fin N)
      simp [onBase,withZero,hx]
    obtain ⟨i,_⟩ := mem_iUnion.mp hh
    have := i.isLt
    omega
  refine stack_block hk ho hs ?_ ?_ hn hB hf
  · intro j z hz
    rw [hw]
    exact mem_iUnion_of_mem j ⟨hz.1,Or.inl hz.2⟩
  · intro j i T hT
    apply hl i
    rcases hT with rfl | rfl | rfl
    · exact ⟨(j,false,true),rfl⟩
    · exact ⟨(j,true,true),rfl⟩
    · exact ⟨(j,true,false),rfl⟩

end

end SharpLN.Presentation
