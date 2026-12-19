module

public import SharpPfaffian.Geometry.Distance

@[expose] public section

/-!
# Costed compact exhaustions of locally closed predicates

A distance graph lifts a base predicate by one coordinate.
This makes all cuts by levels of the distance linear cuts
of a single higher-dimensional source.
-/

namespace SharpLN.Triangular

open LN Presentation Filtration Set Filter Metric SmoothSA

set_option autoImplicit false

noncomputable section

variable {m F D : ℕ} {A : Assignment} {S : Set (RealSpace m)}

structure Margin (A : Assignment) (S : Set (RealSpace m)) (F D : ℕ) where
  f : RealSpace m → ℝ
  lip : LipschitzWith 1 f
  pos : S = closure S ∩ {x | 0 < f x}
  cost : Cost A (m+1) (lift f '' closure S) F D

theorem margin (hm : m ≤ F) (hs : Cost A m S F D) (hl : IsLocallyClosed S) :
    Nonempty (Margin A S (F+4*m+4) (5*D+30*m+34)) := by
  have hc := closure_cost hm hs
  have hM : Cost A m (closure S \ S) (F+2*m+2) (2*D+6*m+8) :=
    (hc.inter hs.compl).enlarge (by omega) (by omega)
  have hk : IsClosed (closure S \ S) := isOpen_compl_iff.mp hl.isOpen_coborder
  obtain ⟨f,hf,he,h⟩ := distance_graph (by omega) hM hk
  refine ⟨⟨f,hf,?_,?_⟩⟩
  · ext x
    simp only [mem_inter_iff,mem_ofPred_eq,he,Set.mem_sdiff]
    exact ⟨fun hx => ⟨subset_closure hx,fun hz => hz.2 hx⟩,
      fun hx => Classical.byContradiction (fun hn => hx.2 ⟨hx.1,hn⟩)⟩
  · rw [lifted_image]
    exact (hc.last.inter h).enlarge (by omega) (by omega)

namespace Margin

variable (h : Margin A S F D)

def level (a : ℝ) := closure S ∩ {x | a ≤ h.f x}

theorem level_closed (a : ℝ) : IsClosed (h.level a) :=
  isClosed_closure.inter (isClosed_le continuous_const h.lip.continuous)

theorem level_cost (hm : m+2 ≤ F) (a : ℝ) : Cost A m (h.level a) F (D+3) := by
  let Z : Set (RealSpace (m+1)) := {z | a ≤ z (Fin.last m)}
  have hc : Cost A (m+1) Z (m+2) 3 := cost_le (BExpr.const _) (BExpr.var _)
  have he : h.level a = Fin.init '' ((lift h.f '' closure S) ∩ Z) := by
    ext x
    constructor
    · rintro ⟨hx,hf⟩
      exact ⟨lift h.f x,⟨mem_image_of_mem _ hx,by simpa [Z,lift] using hf⟩,Fin.init_snoc _ _⟩
    · rintro ⟨_,⟨⟨y,hy,rfl⟩,hf⟩,rfl⟩
      rw [show Fin.init (lift h.f y) = y from Fin.init_snoc _ _]
      exact ⟨hy,by simpa [Z,lift] using hf⟩
  rw [he]
  exact (h.cost.inter hc).project.enlarge (by omega) le_rfl

def compact (k : ℕ) : Compact m :=
  ⟨closedBall 0 k ∩ h.level (1/(k+1 : ℝ)),(isCompact_closedBall _ _).inter_right (h.level_closed _)⟩

theorem compact_cost (hm : m+2 ≤ F) (k : ℕ) :
    Cost A m (h.compact k : Set (RealSpace m)) F (D+6*m+6) := by
  have hc : Cost A m (closedBall 0 (k : ℝ)) (m+1) (6*m+3) :=
    cost_dist_le (fun i => BExpr.var i) (fun _ => BExpr.const 0) (BExpr.const _)
  exact (hc.inter (h.level_cost hm _)).enlarge (by omega) (by omega)

theorem compact_mono : Monotone h.compact := by
  intro i j hij x hx
  refine ⟨closedBall_subset_closedBall (Nat.cast_le.mpr hij) hx.1,hx.2.1,?_⟩
  exact (one_div_le_one_div_of_le (show 0 < (i:ℝ)+1 by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1)).trans hx.2.2

theorem compact_subset (k : ℕ) : (h.compact k : Set (RealSpace m)) ⊆ S := by
  intro x hx
  exact (Set.ext_iff.mp h.pos _).mpr ⟨hx.2.1,(show 0 < 1/(k+1 : ℝ) by positivity).trans_le hx.2.2⟩

theorem contains {x : RealSpace m} (hx : x ∈ S) : ∀ᶠ k in atTop, x ∈ h.compact k := by
  obtain ⟨hh,hpos⟩ := (Set.ext_iff.mp h.pos _).mp hx
  change 0 < h.f x at hpos
  obtain ⟨i,hi⟩ := exists_nat_one_div_lt hpos
  obtain ⟨j,hj⟩ := exists_nat_gt (dist x 0)
  filter_upwards [eventually_ge_atTop i,eventually_ge_atTop j] with k hik hjk
  refine ⟨hj.le.trans (Nat.cast_le.mpr hjk),hh,?_⟩
  exact (one_div_le_one_div_of_le (show 0 < (i:ℝ)+1 by positivity) (by exact_mod_cast Nat.add_le_add_right hik 1)).trans hi.le

theorem capture (B : Finset (RealSpace m)) (hB : (B : Set (RealSpace m)) ⊆ S) :
    ∃ k, (B : Set (RealSpace m)) ⊆ h.compact k :=
  ((eventually_all_finite B.finite_toSet).mpr (fun _ hx => h.contains (hB hx))).exists

theorem union_compact : ⋃ k, (h.compact k : Set (RealSpace m)) = S :=
  Subset.antisymm (iUnion_subset h.compact_subset) (fun _ hx => mem_iUnion.mpr (h.contains hx).exists)

end Margin
end
end SharpLN.Triangular
