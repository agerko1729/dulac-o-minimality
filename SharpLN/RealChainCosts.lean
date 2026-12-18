module

public import SharpLN.LogNoetherian
public import SharpLN.PolynomialNorm
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Real entries of independent LN chains in the original language

Charge the extension, its cell, each chain and the number
of chains to the common budget. No bound on coefficients
of a subsequent real polynomial test is involved.
-/

namespace SharpLN.LN

open Set MvPolynomial

set_option autoImplicit false

noncomputable section

variable {n r K : ℕ} {C : Cell n} {δ : ℝ}

/-- A family of chains on a common extended real cell. -/
structure BoundedChains (C : Cell n) (δ : ℝ) (r K : ℕ) where
  pos : 0 < δ
  small : δ < 1
  ordered : C.orderedOnExtension δ
  domainReal : (C.extend δ).real
  cost : (C.extend δ).budget K
  gap : 1/(1-δ) ≤ K
  count : r ≤ K
  size : Fin r → ℕ
  G : ∀ j, Chain (C.extend δ) (size j)
  weight : ∀ j, (G j).weight ≤ K

namespace BoundedChains

variable (T : BoundedChains C δ r K)

def real := ∀ j x, x ∈ (C.extend δ).realDomain → ∀ i, ((T.G j).value (liftReal x) i).im = 0

abbrev Entries := Σ j : Fin r, Fin (T.size j)

def total := Fintype.card T.Entries

def entry (i : Fin T.total) : Space n → ℂ :=
  let j := (Fintype.equivFin T.Entries).symm i
  fun x => (T.G j.1).value x j.2

theorem total_le : T.total ≤ K*K := by
  have hs (j : Fin r) : T.size j ≤ K := by
    have := ((T.G j).length_le_weight).trans (T.weight j)
    exact Nat.cast_le.mp (show (T.size j : ℝ) ≤ K by linarith [Nat.cast_nonneg (α := ℝ) n])
  unfold total Entries
  rw [Fintype.card_sigma]
  calc
    _ ≤ ∑ _j : Fin r, K := Finset.sum_le_sum fun i _ => by simpa using hs i
    _ = r*K := by simp
    _ ≤ K*K := Nat.mul_le_mul_right _ T.count

theorem sup_le (j : Fin r) : (T.G j).supBound ≤ K := by
  apply le_trans _ (T.weight j)
  unfold Chain.weight
  refine le_add_of_nonneg_left (add_nonneg (by positivity) ?_)
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun a _ =>
    add_nonneg (by positivity) (Polynomial.norm₁_nonneg _)

include T in
private theorem budget_of_function {f : Space n → ℂ}
    (hr : ∀ x ∈ (C.extend δ).realDomain, (f (liftReal x)).im = 0)
    (h : FunctionBudget (C.extend δ) K f (2*K+2)) : GraphBudget C δ f (3*K+2) := by
  refine ⟨T.pos,T.small,T.ordered,T.domainReal,hr,K,2*K+2,T.cost,h,?_⟩
  push_cast
  linarith [T.gap]

theorem entry_budget (h : T.real) (i : Fin T.total) : GraphBudget C δ (T.entry i) (3*K+2) := by
  let j := (Fintype.equivFin T.Entries).symm i
  apply budget_of_function T (fun x hx => h j.1 x hx j.2)
  unfold FunctionBudget
  split
  · exact fun x hx => (((T.G j.1).bounded x hx j.2).trans (sup_le T j.1)).trans
      (Nat.cast_le.mpr (by omega))
  · refine ⟨T.size j.1,T.G j.1,X j.2,?_,?_⟩
    · intro z _
      rw [eval_X]
      rfl
    simp only [totalDegree_X,Polynomial.norm₁_X,Nat.cast_one]
    push_cast
    linarith [T.weight j.1]

private def emptyChain (A : Cell n) : Chain A 0 where
  value _ := 0
  rule i := i.elim0
  supBound := 0
  sup_nonneg := le_rfl
  bounded _ _ i := i.elim0
  analytic _ _ i := i.elim0
  eqn _ _ i := i.elim0

include T in
theorem domain_budget : GraphBudget C δ (fun _ => 0) (3*K+2) := by
  apply budget_of_function T (fun _ _ => rfl)
  unfold FunctionBudget
  split
  · exact fun _ _ => by simp; positivity
  · have he : (emptyChain (C.extend δ)).weight = n := by simp [Chain.weight,emptyChain]
    have hn : (n : ℝ) ≤ K := Nat.cast_le.mpr (length_lt_cell_budget T.cost).le
    refine ⟨0,emptyChain (C.extend δ),0,by simp,?_⟩
    simp only [he,totalDegree_zero,Nat.cast_zero,Polynomial.norm₁_zero,add_zero]
    push_cast
    linarith

end BoundedChains

end

end SharpLN.LN
