module

public import SharpLN.OriginalFormulaCriterion
public import SharpLN.SharpOperations
public import SharpLN.FiberCriterion

@[expose] public section

/-!
# First-order sharp o-minimality in the original language

The graph relation symbols are exactly exp and the original
real LN graphs. Exhaustion is in Mathlib's semantics for
first-order formulas with arbitrary real parameters.
-/

namespace SharpLN.Model

open LN Filtration Set

set_option autoImplicit false

noncomputable section

inductive OriginalGraph : (n : ℕ) → Set (RealSpace n) → Prop where
  | ln {n : ℕ} {C : Cell n} {δ t : ℝ} {f : Space n → ℂ} :
      OriginalCost.Graph C δ f t → OriginalGraph (n+1) (LN.graph C f)
  | exp : OriginalGraph 2 expGraph

/-- Exact graph symbols used by Relation.graph. -/
theorem original_graphs {n : ℕ} {X : Set (RealSpace n)} :
    (∃ F, Atoms 0 n X F 1) ↔ OriginalGraph n X := by
  constructor
  · rintro ⟨F,h⟩
    cases h with
    | exp => exact .exp
    | ln h =>
      obtain ⟨t,ht,_⟩ := OriginalCost.graph_of_budget h
      exact .ln ht
  · intro h
    cases h with
    | exp => exact ⟨2,.exp⟩
    | ln h =>
      obtain ⟨k,hk⟩ := OriginalCost.graph_iff.mp ⟨_,h⟩
      exact ⟨_,.ln hk⟩

/-- Theorem 1.2 and Corollary 1.3 from the factored fiber
estimate, with the same filtration. -/
theorem original_of_fibers (h : FiberDescent.FactoredFiberBound) : Formula.EffectiveOriginalFormulas :=
  Formula.effective_original_formulas (effective_of_fibers h)

/-- Uniform interval partitions for the formulas of Corollary 1.3. -/
theorem formula_partitions (h : Formula.EffectiveOriginalFormulas) :
    ∃ E : ℕ → ℕ, Primrec E ∧ Monotone E ∧
      ∀ K v (p : Formula.Expr 1), p.Admitted Formula.OriginalTests K → p.context ≤ v →
        Unary.IntervalPartition (Unary.trace p.meaning) ((p.degree+2)^E (K+v+1)) := by
  obtain ⟨A,E,U,_,_,pe,me,_,_,hb,_,_,hf⟩ := h
  exact ⟨E,pe,me,fun K v p hp hv => Unary.partition_of_components (hb _ _ _ _ (hf 1 K v p hp hv))⟩

end

end SharpLN.Model
