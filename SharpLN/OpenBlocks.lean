module

public import SharpLN.CompressLeaves
public import SharpLN.CompactPatchSigns
import all SharpLN.CompressLeaves

@[expose] public section

/-!
# Forming tables for relatively closed graph blocks (§9.2)

The ambient set may be the positive locus of any continuous
function with uniform sign costs for closed levels. Intersect
each compact box with a closed upper level before cutting by
the block. Restrict the compactified closure back to the
ambient set to recover the graph exactly.
-/

namespace SharpLN.Presentation

open LN Filtration Set TopologicalSpace

set_option autoImplicit false

noncomputable section

variable {n F D d : ℕ} {X : Set (RealSpace n)} {R : Blocks} {E : ℕ → ℕ}

private def supportAt (f : RealSpace n → ℝ) (hf : Continuous f) (i : ℕ) : Compact n :=
  ⟨(largeBox n i : Set (RealSpace n)) ∩ {x | 1/(i+1 : ℝ) ≤ f x},
    (largeBox n i).isCompact.inter_right (isClosed_le continuous_const hf)⟩

private theorem supportAt_mono {f : RealSpace n → ℝ} {hf : Continuous f} :
    Monotone (supportAt f hf) := by
  intro i j hij x hx
  refine ⟨largeBox_mono hij hx.1, ?_⟩
  have hh : (1 : ℝ)/(j+1) ≤ 1/(i+1) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1)
  exact hh.trans hx.2

private theorem supportAt_pos {f : RealSpace n → ℝ} {hf : Continuous f}
    (i : ℕ) : (supportAt f hf i : Set (RealSpace n)) ⊆ {x | 0 < f x} :=
  fun _ hx => (show 0 < (1 : ℝ)/(i+1) by positivity).trans_le hx.2

private theorem supportAt_covers {f : RealSpace n → ℝ} {hf : Continuous f}
    {x : RealSpace n} (hx : 0 < f x) : ∃ i, x ∈ supportAt f hf i := by
  obtain ⟨i, hi⟩ := largeBox_covers x
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt hx
  let k := i+j
  have hki : i ≤ k := Nat.le_add_right _ _
  have hkj : j ≤ k := Nat.le_add_left _ _
  have hh : (1 : ℝ)/(k+1) ≤ 1/(j+1) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hkj 1)
  exact ⟨k, largeBox_mono hki hi, hh.trans hj.le⟩

theorem table_diff {A : Assignment} {g : ℝ → ℝ} {Y : Set (RealSpace n)}
    (hx : table g A n X F D) (hy : table g A n Y F D) : table g A n (X \ Y) F (2*D) := by
  refine table_boolean [X,Y] hx.1 ?_ ?_
  · exact fun x y h => and_congr (h X (by simp)) (not_congr (h Y (by simp)))
  · simpa using And.intro hx hy

/-- A relatively closed block over a positive ambient locus. -/
theorem SourceEstimate.open_block (h : SourceEstimate R E) {f : RealSpace n → ℝ}
    (hf : LevelCosts f d) (hn : n ≤ F) (hF : 1 ≤ F)
    (hB : R n {x | 0 < f x} X F D) (hcl : X = {x | 0 < f x} ∩ closure X) :
    table compress (sources R) n X (F+F) (2 * atomDegree E F (D+d)) := by
  let K (i : ℕ) := supportAt f hf.continuous i
  let p (i : ℕ) : Compact n :=
    ⟨(K i : Set (RealSpace n)) ∩ closure X, (K i).isCompact.inter_right isClosed_closure⟩
  have he (i : ℕ) : (p i : Set (RealSpace n)) = (K i : Set (RealSpace n)) ∩ X := by
    ext x
    exact ⟨fun hx => ⟨hx.1, hcl.symm ▸ ⟨supportAt_pos i hx.1, hx.2⟩⟩,
      fun hx => ⟨hx.1, subset_closure hx.2⟩⟩
  have hm : Monotone p := fun _ _ hij _ hx => ⟨supportAt_mono hij hx.1, hx.2⟩
  have hU : ⋃ i, (p i : Set (RealSpace n)) = X := by
    simp only [he]
    refine Subset.antisymm (iUnion_subset fun _ => inter_subset_right) ?_
    intro x hx
    obtain ⟨i, hi⟩ := supportAt_covers (hf := hf.continuous) (hcl ▸ hx).1
    exact mem_iUnion.mpr ⟨i, hi, hx⟩
  have hs (i : ℕ) : sources R n (p i : Set (RealSpace n)) F (D+d+2*F+3) :=
    ⟨hn, _, X, 1, max n F, max 1 D, 2*n+2+d, K i, BlockProduct.block hB, hF,
      max_le hn le_rfl, by omega, by omega, supportAt_pos i,
      (signs_box _ _).inter (hf.upper _), he i⟩
  have ht : table compress (sources R) n (closure X) (F+F) (atomDegree E F (D+d)) := by
    rw [← recover X]
    exact table_leaf (by omega) (h.compressed hm hs hU)
  have hneg := h.closed_signs (D := D+d) hn (isClosed_le hf.continuous continuous_const)
    ((hf.lower 0).mono (by omega))
  have hh : X = closure X \ {x | f x ≤ 0} := by
    ext x
    change x ∈ X ↔ x ∈ closure X ∧ ¬ f x ≤ 0
    rw [not_le]
    exact (Set.ext_iff.mp hcl x).trans and_comm
  exact hh.symm ▸ table_diff ht hneg

end

end SharpLN.Presentation
