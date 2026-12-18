module

public import SharpLN.StackCompatibility
public import SharpLN.CellRefinement

@[expose] public section

/-!
# Assembling vertical pieces over different bases (§9.3)

A block partitions the cylinder over part of the base.
The projections inside the block need not agree. The
common refinement can therefore be deferred until all
the blocks have been assembled.
-/

namespace SharpLN.Presentation

open LN Filtration Set

set_option autoImplicit false

noncomputable section

variable {n N k M m F D : ℕ} {A : Assignment} {B : Set (RealSpace n)}
variable {X : Fin N → Set (RealSpace (n+1))}

structure VerticalBlock (X : Fin N → Set (RealSpace (n+1))) (B : Set (RealSpace n)) (m : ℕ) where
  part : Fin m → Set (RealSpace (n+1))
  fits : ∀ i, part i ⊆ Fin.init ⁻¹' B
  above : ∀ i, Above (Fin.init '' part i) (part i)
  covers : ∀ z : RealSpace (n+1), Fin.init z ∈ B → ∃ i, z ∈ part i
  separate : ∀ i j, i ≠ j → Disjoint (part i) (part j)
  compatible : ∀ i j, part i ⊆ X j ∨ Disjoint (part i) (X j)

theorem stack_block {f : Fin k → RealSpace n → ℝ} (hk : 0 < k)
    (ho : ∀ x ∈ B, StrictMono (fun i => f i x)) (hs : ∀ i, SectionOn B (f i))
    (hb : ∀ j, onBase B (boundaryHeights (X j)) ⊆ walls B f)
    (hl : ∀ j i T, T = X j ∨ T = rightLabel (X j) ∨ T = leftLabel (X j) →
      sectionGraph B (f i) ⊆ T ∨ Disjoint (sectionGraph B (f i)) T)
    (hn : n+1 ≤ F) (hB : Cost A n B F D)
    (hf : ∀ i, Cost A (n+1) (sectionGraph B (f i)) F D) :
    ∃ P : VerticalBlock X B (2*k+1), ∀ i, Cost A (n+1) (P.part i) (F+n+3) (2*(D+5)) := by
  classical
  have ht : Fintype.card (StackIndex k) = 2*k+1 := by simp [StackIndex]; omega
  let e : Fin (2*k+1) ≃ StackIndex k := ht ▸ (Fintype.equivFin (StackIndex k)).symm
  let p i := stack B f (e i)
  have ha i : Above B (p i) := stack_above hs ho _
  have hg i : Above (Fin.init '' p i) (p i) := by rw [(ha i).projection]; exact ha i
  have hc (z : RealSpace (n+1)) (hz : Fin.init z ∈ B) : ∃ i, z ∈ p i := by
    obtain ⟨i,hi⟩ := stack_covers ho z hz
    exact ⟨e.symm i,by simpa [p] using hi⟩
  have hd i j (h : i ≠ j) : Disjoint (p i) (p j) :=
    Set.disjoint_left.mpr fun _ hx hy => h (e.injective (stack_unique ho hx hy))
  exact ⟨⟨p,fun i _ hx => (ha i).base hx,hg,hc,hd,
    fun i j => stack_compatible hk ho (hb j) (hl j) _⟩,fun i => stack_cost hn hB hf _⟩

theorem assemble_blocks (b : Fin m → Set (RealSpace n))
    (hcover : ∀ x, ∃ i, x ∈ b i) (hdis : ∀ i j, i ≠ j → Disjoint (b i) (b j))
    (hblocks : ∀ i, ∃ l ≤ M, ∃ P : VerticalBlock X (b i) l,
      ∀ j, Cost A (n+1) (P.part j) F D) :
    ∃ L ≤ m*M, ∃ P : VerticalPartition X L, ∀ j, Cost A (n+1) (P.part j) F D := by
  classical
  choose l hl C hC using hblocks
  let I := Σ i : Fin m, Fin (l i)
  let L := Fintype.card I
  have hL : L ≤ m*M := calc
    _ = ∑ i, l i := by simp [L,I,Fintype.card_sigma]
    _ ≤ ∑ _i : Fin m, M := Finset.sum_le_sum fun i _ => hl i
    _ = _ := by simp
  let e := (Fintype.equivFin I).symm
  let p (i : I) := (C i.1).part i.2
  have hc (z : RealSpace (n+1)) : ∃ i : Fin L, z ∈ p (e i) := by
    obtain ⟨i,hi⟩ := hcover (Fin.init z)
    obtain ⟨j,hj⟩ := (C i).covers z hi
    refine ⟨e.symm ⟨i,j⟩,?_⟩
    rw [e.apply_symm_apply]
    exact hj
  have hd (i j : I) (h : i ≠ j) : Disjoint (p i) (p j) := by
    obtain ⟨a,r⟩ := i
    obtain ⟨d,s⟩ := j
    by_cases ha : a = d
    · subst d
      exact (C a).separate r s (fun he => h (he ▸ rfl))
    · exact Set.disjoint_left.mpr fun _ hx hy =>
        Set.disjoint_left.mp (hdis _ _ ha) ((C a).fits r hx) ((C d).fits s hy)
  exact ⟨L,hL,⟨fun i => p (e i),fun i => (C _).above _,hc,
    fun i j h => hd _ _ (fun he => h (e.injective he)),fun i j => (C _).compatible _ j⟩,
    fun i => hC _ _⟩

end

end SharpLN.Presentation
