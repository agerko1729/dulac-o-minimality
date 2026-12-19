module

public import SharpLN.CompressGraph
import Mathlib.Topology.Algebra.MvPolynomial

@[expose] public section

/-!
# Atomic compact presentations (§9.2)

For closed sets take an increasing sequence of compact box cuts.
This gives presentations for polynomial equations and for every
closed graph block with full ambient support. In particular an
unrestricted exponential block may be used.
-/

namespace SharpLN.Presentation

open LN Filtration FiberDescent Set TopologicalSpace MvPolynomial

set_option autoImplicit false

noncomputable section

variable {n F D : ℕ} {X : Set (RealSpace n)} {R : Blocks} {E : ℕ → ℕ}

private def largeBox (n i : ℕ) : Compact n :=
  ⟨Icc (fun _ => -(i:ℝ)) (fun _ => i), isCompact_Icc⟩

private theorem largeBox_mono : Monotone (largeBox n) := by
  intro i j h x hx
  have hh : (i:ℝ) ≤ j := by exact_mod_cast h
  exact ⟨fun l => (neg_le_neg hh).trans (hx.1 l), fun l => (hx.2 l).trans hh⟩

private theorem largeBox_covers (x : RealSpace n) : ∃ i, x ∈ largeBox n i := by
  obtain ⟨i, hi⟩ := exists_nat_gt ‖x‖
  have h (l : Fin n) : |x l| ≤ (i : ℝ) := by
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm x l).trans hi.le
  exact ⟨i, fun l => (abs_le.mp (h l)).1, fun l => (abs_le.mp (h l)).2⟩

private def boxCut (X : Set (RealSpace n)) (hc : IsClosed X) (i : ℕ) : Compact n :=
  ⟨(largeBox n i : Set (RealSpace n)) ∩ X, (largeBox n i).isCompact.inter_right hc⟩

private theorem boxCut_mono (hc : IsClosed X) : Monotone (boxCut X hc) :=
  fun _ _ h _ hx => ⟨largeBox_mono h hx.1, hx.2⟩

private theorem boxCut_union (hc : IsClosed X) : (⋃ i, (boxCut X hc i : Set (RealSpace n))) = X := by
  refine Subset.antisymm (iUnion_subset fun _ => inter_subset_right) ?_
  intro x hx
  obtain ⟨i, hi⟩ := largeBox_covers x
  exact mem_iUnion.mpr ⟨i, hi, hx⟩

/-- Common bound for graph blocks and polynomial tests. -/
def atomDegree (E : ℕ → ℕ) (F D : ℕ) :=
  fullDegree E (F+F) (mappedDegree F (D + 2*F + 3)) + 1

theorem SourceEstimate.closed_block (h : SourceEstimate R E)
    (hn : n ≤ F) (hf : 1 ≤ F) (hB : R n univ X F D) (hc : IsClosed X) :
    table compress (sources R) n X (F+F) (atomDegree E F D) := by
  have hs (i : ℕ) : sources R n (boxCut X hc i : Set (RealSpace n)) F (D+2*F+3) :=
    ⟨hn, univ, X, 1, max n F, max 1 D, 2*n+2, largeBox n i, BlockProduct.block hB,
      hf, max_le hn le_rfl, by omega, by omega, subset_univ _, signs_box _ _, rfl⟩
  exact table_recover hc (by omega) (h.compressed (boxCut_mono hc) hs (boxCut_union hc))

theorem SourceEstimate.exp (h : SourceEstimate R E) (hB : R 2 univ expGraph 2 1) :
    table compress (sources R) 2 expGraph 4 (atomDegree E 2 1) :=
  h.closed_block le_rfl (by decide) hB
    (isClosed_eq (continuous_apply 1) (Real.continuous_exp.comp (continuous_apply 0)))

theorem SourceEstimate.closed_signs (h : SourceEstimate R E) (hn : n ≤ F)
    (hc : IsClosed X) (hx : Signs X (D+1)) :
    table compress (sources R) n X (F+F) (atomDegree E F D) := by
  have hs (i : ℕ) : sources R n (boxCut X hc i : Set (RealSpace n)) F (D+2*F+3) := by
    refine signs_source _ hn (by omega) ?_
    have hh : Signs (largeBox n i : Set (RealSpace n)) (2*n+2) := signs_box _ _
    exact (hh.inter hx).mono (by omega)
  exact table_recover hc (by omega) (h.compressed (boxCut_mono hc) hs (boxCut_union hc))

theorem SourceEstimate.poly (h : SourceEstimate R E) (p : MvPolynomial (Fin n) ℝ)
    (hn : n ≤ F) (hd : p.totalDegree ≤ D) :
    table compress (sources R) n (Filtration.zeros p) (F+F) (atomDegree E F D) := by
  apply h.closed_signs hn (isClosed_eq p.continuous_eval continuous_const)
  refine ⟨{p}, by simp, ?_, fun x y he => (he p (Finset.mem_singleton_self _)).2⟩
  simp only [Finset.mem_singleton, forall_eq]
  omega

end

end SharpLN.Presentation
