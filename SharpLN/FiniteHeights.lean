module

public import SharpLN.VerticalLabels
public import SharpLN.FormulaCopy
public import SharpLN.UnaryCells
import all SharpLN.UnaryCells

@[expose] public section

/-!
# Fiber boundaries from the sharp component axiom (§9.3)

Fixing a base point uses one scalar free variable. The
boundary lies among the endpoint marks of the unary
partition. Its cardinality bound is uniform in the point.
-/

namespace SharpLN.Presentation

open LN Filtration Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

variable {n F D : ℕ} {A : Assignment} {X : Set (RealSpace (n+1))}

theorem marked_frontier {S : Set ℝ} {M : ℕ} (h : Unary.IntervalPartition S M) :
    ∃ T : Finset ℝ, T.card ≤ 4*M ∧ frontier S = T := by
  classical
  obtain ⟨T,hc,ht⟩ := Unary.marks h
  have hs : frontier S ⊆ T := by
    intro x hx
    by_contra hn
    have he : ∀ᶠ y in 𝓝 x, Unary.Same T x y := by
      apply (eventually_all_finite T.finite_toSet).mpr
      intro t ht
      have hh : x ≠ t := by rintro rfl; exact hn ht
      rcases lt_or_gt_of_ne hh with h | h
      · filter_upwards [isOpen_Iio.mem_nhds h] with y hy
        exact ⟨iff_of_true h hy, iff_of_false h.not_gt (not_lt.mpr hy.le)⟩
      · filter_upwards [isOpen_Ioi.mem_nhds h] with y hy
        exact ⟨iff_of_false h.not_gt (not_lt.mpr hy.le), iff_of_true h hy⟩
    rw [frontier_eq_closure_inter_closure] at hx
    obtain ⟨y,hy,hy'⟩ := mem_closure_iff_nhds.mp hx.1 _ he
    obtain ⟨z,hz,hz'⟩ := mem_closure_iff_nhds.mp hx.2 _ he
    exact hz' (ht _ _ hz (ht _ _ (fun t h => ⟨(hy t h).1.symm, (hy t h).2.symm⟩) hy'))
  have hf := T.finite_toSet.subset hs
  refine ⟨hf.toFinset, le_trans (Finset.card_le_card ?_) hc, hf.coe_toFinset.symm⟩
  intro x hx
  exact hs (hf.mem_toFinset.mp hx)

theorem fiber_cost (hn : n+1 ≤ F) (h : Cost A (n+1) X F D) (x : RealSpace n) :
    Cost A 1 (Unary.line (fiber X x)) (F+1) (D+2) := by
  let σ : Fin (n+1) → Formula.Arg 1 := Fin.snoc (fun i => .inr (x i)) (.inl 0)
  have he (u : RealSpace 1) : Formula.args σ u = Fin.snoc x (u 0) := by
    refine funext (Fin.lastCases ?_ (fun i => ?_)) <;> simp [σ,Formula.args]
  have hs : Unary.line (fiber X x) = Formula.args σ ⁻¹' X := by
    ext u; simp [Unary.line, fiber, he]
  rw [hs]
  exact Formula.pullback h hn σ

/-- Equality of the boundary relation with the finite fibers
also handles empty fibers. -/
theorem finite_boundary {e : ℕ → ℕ}
    (hb : ∀ (Y : Set (RealSpace 1)) (F D : ℕ), Cost A 1 Y F D → b₀ Y ≤ (↑((D+2)^e F) : ℕ∞))
    (hn : n+1 ≤ F) (h : Cost A (n+1) X F D) :
    ∃ s : RealSpace n → Finset ℝ, ∀ x, (s x).card ≤ 4*(D+4)^e (F+1) ∧
      fiber (boundaryHeights X) x = s x := by
  have hi (x : RealSpace n) := Unary.partition_of_components (hb _ _ _ (fiber_cost hn h x))
  choose s hs he using fun x => marked_frontier (hi x)
  refine ⟨s,fun x => ⟨hs x,?_⟩⟩
  have ht : Unary.trace (Unary.line (fiber X x)) = fiber X x := rfl
  rw [← he x, ht]
  ext t
  simp [fiber, boundaryHeights]

end

end SharpLN.Presentation
