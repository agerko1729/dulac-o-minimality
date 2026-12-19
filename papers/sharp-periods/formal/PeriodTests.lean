module

public import PeriodChains
public import PeriodPsi
public import SharpLN.ExpressionCriterion

@[expose] public section

/-!
# The whole tuple graph as one quadratic test

Keep the graph variables free and compare them with the entries of the
extended chain. A sum of squares uses degree two regardless of the number
of entries. The sign predicate also imposes the nominal domain.
-/

set_option autoImplicit false

noncomputable section

open Set MvPolynomial SharpLN.LN SharpLN.Filtration SharpLN.Formula SharpLN.Presentation

namespace SharpPeriods.Boxes

variable {n m s k : ℕ}

private def matchPoly {a : ℕ} (f : Fin m → Fin a) : MvPolynomial (Fin (n + m + (a + a))) ℝ :=
  ∑ i, (X ((Fin.natAdd n i).castAdd (a + a)) - X (Fin.natAdd (n + m) ((f i).castAdd a))) ^ 2

private theorem match_degree {a : ℕ} (f : Fin m → Fin a) :
    (matchPoly (n := n) f).totalDegree ≤ 2 := by
  apply totalDegree_finsetSum_le
  intro i _
  refine (totalDegree_pow _ _).trans ?_
  have h (j l : Fin (n + m + (a + a))) : (X j - X l : MvPolynomial _ ℝ).totalDegree ≤ 1 :=
    (totalDegree_sub _ _).trans (by simp)
  exact Nat.mul_le_mul_left _ (h _ _)

private theorem match_iff {δ : ℝ} (G : Tuple n m s k) (T : BoundedChains (box s 1 n) δ 1 (price k))
    (f : Fin m → Fin T.total) (hf : ∀ z i, T.entry (f i) z = G.value z i) :
    chainSign T (left n m) .zero (matchPoly f) = G.graph := by
  ext x
  simp only [chainSign, Tuple.graph, signLiteral, zeros, mem_ofPred_eq, box_realDomain]
  refine and_congr_right fun _ => ?_
  simp only [matchPoly, map_sum, eval_pow, eval_sub, eval_X, join, chainValues,
    Fin.append_left, Fin.append_right, hf]
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)]
  simp only [Finset.mem_univ, true_implies, sq_eq_zero_iff, sub_eq_zero]
  rfl

/-- Uniform integer costs of the chain test, before regrading. -/
theorem Tuple.test_cost (G : Tuple n m s k) :
    ∃ f ≤ n + m + price k, ∃ d ≤ 3, TestAtoms (n + m) G.graph f d := by
  obtain ⟨δ, T, e, he⟩ := G.presentation
  have h := TestAtoms.chains T (left n m) .zero (matchPoly e)
  rw [match_iff G T e he] at h
  refine ⟨_, ?_, _, ?_, h⟩
  · have := price_large k
    have := G.level
    omega
  · have := match_degree (n := n) e
    omega

/-- The multiplicative and additive losses needed to transfer *every*
formula are paid just once. -/
theorem transfer {A : Assignment} (h : Rules A 0)
    (ht : ∀ n X F D, TestAtoms n X F D → A n X F D)
    {X : Set (RealSpace n)} {F D : ℕ} (hX : Psi n X F D) : scaled A price n X F D := by
  have hpos (f : ℕ) : 1 ≤ price f := (Nat.succ_le_succ (Nat.zero_le f)).trans (price_large f)
  have hB := h.scaled price_mono hpos
  have leaves : ∀ n X F D, Leaves n X F D → Cost (scaled A price) n X (F + 0) (1 * D) := by
    intro a X F D he
    simp only [add_zero, one_mul]
    apply Cost.atom
    cases he with
    | exp => exact hB.generators _ _ _ _ .exp
    | @tuple n m s k G =>
      obtain ⟨f, hf, d, hd, hG⟩ := G.test_cost
      have h₁ := price_mono (le_max_left k (n + m))
      have h₂ := price_large k
      have h₃ := G.level
      refine ⟨le_max_right _ _, h.closed _ _ _ _
        ((Cost.atom (ht _ _ _ _ hG)).enlarge (by omega) (by omega))⟩
  apply hB.closed
  simpa only [add_zero, one_mul] using
    change_generators (fun _ => 0) (fun _ => 1) monotone_const monotone_const (fun _ => le_rfl) leaves hX

end SharpPeriods.Boxes
