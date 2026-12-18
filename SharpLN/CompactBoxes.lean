module

public import SharpLN.CompactCuts
public import SharpLN.NullLimits

@[expose] public section

/-!
# Nullity for the compact presentation family (§7.2)

A uniform source estimate for constraints by closed coordinate
boxes is enough, including degenerate boxes with empty interior.
-/

namespace SharpLN.Presentation

open LN Filtration Set TopologicalSpace Filter MeasureTheory
open scoped Topology

set_option autoImplicit false

noncomputable section

variable {n F D G c M : ℕ} {A : Assignment}

private def violationTerm (a b : RealSpace n) : Option (Fin n) → RealSpace n → ℝ
  | none, _ => 0
  | some j, x => max (a j - x j) (x j - b j)

private def violation (a b : RealSpace n) (x : RealSpace n) :=
  Finset.univ.sup' Finset.univ_nonempty (fun i => violationTerm a b i x)

private theorem continuous_violation (a b : RealSpace n) : Continuous (violation a b) := by
  apply Continuous.finset_sup'_apply
  intro j _
  cases j with
  | none => exact continuous_const
  | some j =>
    change Continuous (fun x : RealSpace n => max (a j - x j) (x j - b j))
    fun_prop

private theorem violation_box (a b : RealSpace n) (r : ℝ) (hr : 0 ≤ r) :
    {x | violation a b x ≤ r} = Icc (fun j => a j - r) (fun j => b j + r) := by
  ext x
  change violation a b x ≤ r ↔ _
  rw [violation, Finset.sup'_le_iff]
  constructor
  · intro h
    have hl (i : Fin n) : max (a i - x i) (x i - b i) ≤ r := h (some i) (Finset.mem_univ _)
    exact ⟨fun i => sub_le_comm.mp (le_max_left _ _ |>.trans (hl i)),
      fun i => sub_le_iff_le_add'.mp (le_max_right _ _ |>.trans (hl i))⟩
  · intro h i _
    cases i with
    | none => exact hr
    | some j =>
      exact max_le (sub_le_comm.mp (h.1 j)) (sub_le_iff_le_add'.mpr (h.2 j))

theorem family_box {K : Compact n} (h : K ∈ family A n F D) (hg : F ≤ G)
    (hb : ∀ a b : RealSpace n, CutBounds A (Icc a b) F D G c M) (a b : RealSpace n) :
    ∃ L ∈ family A n G (cutDegree D c M), (L : Set (RealSpace n)) = (K : Set (RealSpace n)) ∩ Icc a b := by
  refine ⟨cut (violation a b) (continuous_violation a b) 0 K, family_cut h hg _ _ ?_, ?_⟩
  · intro r hr
    rw [violation_box a b r hr.le]
    exact hb _ _
  · change (K : Set (RealSpace n)) ∩ {x | violation a b x ≤ 0} = _
    rw [violation_box a b 0 le_rfl]
    simp only [sub_zero, add_zero]

/-- Lemma on null limits for primitive presentations and their
iterated compact limits, with the source hypothesis made explicit. -/
theorem family_null_limit {p : ℕ → Compact n} {L : Compact n}
    (h : Tendsto p atTop (𝓝 L))
    {v w : RealSpace n} (hw : ∀ i, (p i : Set (RealSpace n)) ⊆ Icc v w)
    (hp : ∀ i, p i ∈ family A n F D)
    (hg : F ≤ G) (hb : ∀ a b : RealSpace n, CutBounds A (Icc a b) F D G c M)
    (hz : ∀ i, volume (p i : Set (RealSpace n)) = 0) :
    volume (L : Set (RealSpace n)) = 0 := by
  refine null_limit (M := cutDegree D c M) h hw ?_ hz
  intro i a b
  obtain ⟨K, hK, he⟩ := family_box (hp i) hg hb a b
  rw [← he]
  exact family_components hK

end

end SharpLN.Presentation
