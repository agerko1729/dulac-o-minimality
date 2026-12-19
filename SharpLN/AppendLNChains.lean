module

public import SharpLN.LogNoetherian
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Concatenating chains on the same LN cell

Derivative rules depend only on the corresponding block.
The new weight is at most the sum of the input weights.
-/

namespace SharpLN.LN.Chain

open MvPolynomial SharpLN.Polynomial

set_option autoImplicit false

noncomputable section

variable {n m k : ℕ} {C : Cell n}

private theorem norm_rename {σ τ : Type*} (j : σ → τ) (p : MvPolynomial σ ℂ) :
    norm₁ (rename j p) ≤ norm₁ p := by
  classical
  conv_lhs => rw [as_sum p, map_sum]
  refine (norm₁_sum_le _ _).trans_eq ?_
  simp only [rename_monomial,norm₁_monomial]
  rfl

variable (G : Chain C m) (H : Chain C k)

def append : Chain C (m+k) where
  value z := Fin.append (G.value z) (H.value z)
  rule := Fin.append (fun i j => rename (Fin.castAdd k) (G.rule i j))
    (fun i j => rename (Fin.natAdd m) (H.rule i j))
  supBound := G.supBound + H.supBound
  sup_nonneg := add_nonneg G.sup_nonneg H.sup_nonneg
  bounded z hz i := by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [Fin.append_left]
      exact (G.bounded _ hz _).trans (le_add_of_nonneg_right H.sup_nonneg)
    rw [Fin.append_right]
    exact (H.bounded _ hz _).trans (le_add_of_nonneg_left G.sup_nonneg)
  analytic z hz i := by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa only [Fin.append_left] using G.analytic _ hz j
    simpa only [Fin.append_right] using H.analytic _ hz j
  eqn z hz i j := by
    refine Fin.addCases (fun a => ?_) (fun a => ?_) i
    · simpa only [Fin.append_left,eval_rename,Function.comp_def] using G.eqn _ hz a j
    simpa only [Fin.append_right,eval_rename,Function.comp_def] using H.eqn _ hz a j

private theorem sum_rename {m' : ℕ} (j : Fin m → Fin m') :
    (∑ i, ∑ a, ((rename j (G.rule i a)).totalDegree + norm₁ (rename j (G.rule i a)))) ≤
      ∑ i, ∑ a, ((G.rule i a).totalDegree + norm₁ (G.rule i a)) := by
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun a _ => add_le_add ?_ (norm_rename _ _)
  exact Nat.cast_le.mpr (totalDegree_rename_le _ _)

theorem append_weight : (G.append H).weight ≤ G.weight + H.weight := by
  unfold weight
  rw [Fin.sum_univ_add]
  simp only [append,Fin.append_left,Fin.append_right,Nat.cast_add]
  have hl := sum_rename G (Fin.castAdd k)
  have hr := sum_rename H (Fin.natAdd m)
  linarith [Nat.cast_nonneg (α := ℝ) n]

end

end SharpLN.LN.Chain
