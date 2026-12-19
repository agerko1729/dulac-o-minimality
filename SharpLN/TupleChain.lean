module

public import SharpLN.OriginalCost
public import SharpLN.FramePullbacks

@[expose] public section

/-!
# A common chain for a tuple of original presentations

Concatenate the states. Renaming the variables of each
rule preserves its degree and coefficient norm bound.
No reality condition is needed for this construction.
-/

namespace SharpLN.LN.CellZeros

open OriginalCost Annular.FrameChart
open SharpLN.Polynomial (norm₁)

noncomputable section

set_option autoImplicit false

variable {n r k : ℕ} {C : Cell n}

structure Bundle (C : Cell n) (r k : ℕ) where
  count : r ≤ k
  size : Fin r → ℕ
  G : ∀ j, OriginalCost.Family C (size j)
  weight : ∀ j, (G j).weight ≤ k

namespace Bundle

variable (T : Bundle C r k)

def total := Fintype.card (Σ j, Fin (T.size j))

def idx : (Σ j, Fin (T.size j)) ≃ Fin T.total := Fintype.equivFin _

def liftIndex (j : Fin r) (a : Fin (T.size j)) := T.idx ⟨j,a⟩

def values (x : Space n) (a : Fin T.total) : ℂ :=
  let q := T.idx.symm a
  (T.G q.1).value x q.2

theorem values_lift (x : Space n) (j : Fin r) : T.values x ∘ T.liftIndex j = (T.G j).value x := by
  funext a
  exact congrArg (fun q : Σ j, Fin (T.size j) => (T.G q.1).value x q.2)
    (T.idx.symm_apply_apply ⟨j,a⟩)

def rules (a : Fin T.total) (i : Fin n) :=
  let q := T.idx.symm a
  subst (T.liftIndex q.1) ((T.G q.1).rule q.2 i)

variable {t : ℕ} (h : C.budget t)

def frozen (j : Fin r) : LN.Chain C (T.size j) :=
  LN.Chain.ofWithin (T.G j).value (T.G j).rule (T.G j).supBound (T.G j).sup_nonneg h
    (T.G j).bounded (T.G j).analytic (T.G j).eqn

include h in
theorem size_le (j : Fin r) : T.size j ≤ k := by
  have hs := (T.frozen h j).length_le_weight.trans (T.weight j)
  exact (Nat.cast_le (α := ℝ)).mp ((le_add_of_nonneg_left (Nat.cast_nonneg _)).trans hs)

include h in
theorem total_le : T.total ≤ k*k := by
  unfold total
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  calc
    _ ≤ ∑ _j : Fin r, k := Finset.sum_le_sum (fun j _ => T.size_le h j)
    _ ≤ _ := by simpa using Nat.mul_le_mul_right k T.count

include h in
theorem rules_le (a : Fin T.total) (i : Fin n) :
    (T.rules a i).totalDegree + norm₁ (T.rules a i) ≤ k := by
  let q := T.idx.symm a
  have hs := ((T.frozen h q.1).rule_le_weight q.2 i).trans (T.weight q.1)
  exact (add_le_add (Nat.cast_le.mpr (degree_subst_le _ _)) (norm_subst_le _ _)).trans hs

def joined : OriginalCost.Family C T.total where
  value := T.values
  rule := T.rules
  supBound := k
  sup_nonneg := Nat.cast_nonneg _
  bounded x hx a := by
    let q := T.idx.symm a
    exact ((T.G q.1).bounded x hx q.2).trans ((T.frozen h q.1).sup_le_weight.trans (T.weight q.1))
  analytic a := by
    let q := T.idx.symm a
    exact (T.G q.1).analytic q.2
  eqn x hx a i := by
    let q := T.idx.symm a
    change _ = MvPolynomial.eval (T.values x) (subst (T.liftIndex q.1) ((T.G q.1).rule q.2 i))
    rw [eval_subst,values_lift]
    exact (T.G q.1).eqn x hx q.2 i

end Bundle
end
end SharpLN.LN.CellZeros
