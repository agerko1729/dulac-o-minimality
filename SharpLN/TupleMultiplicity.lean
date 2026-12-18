module

public import SharpLN.TupleChain
public import SharpLN.IntrinsicOriginal

@[expose] public section

/-!
# Zero counts on cells with many separately charged chains

The input format bounds the number of chains, the
individual weights, the extended cell and the inverse
extension gap. The complex cell need not be real.
-/

namespace SharpLN.LN.CellZeros

open Annular Multiplicity OriginalCost Set
open SharpLN.Polynomial (norm₁)

noncomputable section

set_option autoImplicit false

variable {n r k f : ℕ} {δ : ℝ} {C : Cell n}

theorem length_le_cell {t : ℝ} (h : OriginalCost.cell C t) : (n : ℝ) ≤ t := by
  induction C generalizing t with
  | nil => simpa using (OriginalCost.cell_nonneg h)
  | snoc C F ih =>
    obtain ⟨_,c,u,hc,hu,ht⟩ := h
    have hs := OriginalCost.radii_nonneg hu (OriginalCost.cell_nonneg hc)
    push_cast
    linarith [ih hc]

def jointFormat (k : ℕ) := k+1+k*k+k*k*((k+1)*k)+k

theorem jointFormat_primrec : Primrec jointFormat :=
  Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_add.comp .succ (Primrec.nat_mul.comp .id .id))
    (Primrec.nat_mul.comp (Primrec.nat_mul.comp .id .id) (Primrec.nat_mul.comp .succ .id))) .id

theorem Bundle.charge (T : Bundle C r k) (h : C.budget f) (hn : n ≤ k+1) :
    (T.joined h).weight ≤ jointFormat k := by
  change (n : ℝ) + T.total + (∑ i, ∑ j, ((T.rules i j).totalDegree + norm₁ (T.rules i j))) + k ≤ _
  calc
    _ ≤ (n : ℝ) + T.total + (∑ _i : Fin T.total, ∑ _j : Fin n, (k : ℝ)) + k := by
      apply add_le_add_left
      apply add_le_add_right
      exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => T.rules_le h i j
    _ = ↑(n + T.total + T.total*(n*k)+k) := by simp
    _ ≤ _ := by
      apply Nat.cast_le.mpr
      unfold jointFormat
      have ht := T.total_le h
      gcongr

def tupleSystem (T : Bundle (C.extend δ) r k) (P : Test C T.total)
    (z : Space C.dim) (i : Fin C.dim) := onGraph (P i) T.values (C.pad z)

def TupleEstimate (E : ℕ → ℕ) : Prop :=
  ∀ (n r k d : ℕ) (C : Cell n) (δ : ℝ) (T : Bundle (C.extend δ) r k) (P : Test C T.total),
    0 < δ → δ < 1 → 1/(1-δ) ≤ (k : ℝ) → C.orderedOnExtension δ →
    (∀ ε : ℝ, 0 < ε → ∃ c, OriginalCost.cell (C.extend δ) c ∧ c ≤ (k : ℝ)+ε) →
    (∀ i, (P i).totalDegree ≤ d) → ∃ s : Finset (Space C.dim),
      (↑s : Set _) = C.intrinsic ∩ isolated (tupleSystem T P) ∧
      (∀ x ∈ s, 0 < mult (tupleSystem T P) x ∧
        HasMultiplicity (tupleSystem T P) x (mult (tupleSystem T P) x)) ∧
      ∑ x ∈ s, mult (tupleSystem T P) x ≤ (d+2)^E k

theorem tuple_of_original {E : ℕ → ℕ} (h : OriginalEstimate E) : TupleEstimate (E ∘ jointFormat) := by
  intro n r k d C δ T P hp hl hg ho hc hd
  obtain ⟨t,ht,hs⟩ := hc 1 zero_lt_one
  have ht' : t ≤ (↑(k+1) : ℝ) := by simpa using hs
  have hn : n ≤ k+1 := (Nat.cast_le (α := ℝ)).mp ((length_le_cell ht).trans ht')
  have hb := Individual.cell_budget (OriginalCost.cell_individual ht ht') hn le_rfl
  have hk : k+1 ≤ jointFormat k := by unfold jointFormat; omega
  have hk' : k ≤ jointFormat k := (Nat.le_add_right _ _).trans hk
  exact h n T.total (jointFormat k) d C δ (T.joined hb) P hp hl (hg.trans (Nat.cast_le.mpr hk')) ho
    ⟨t,ht'.trans (Nat.cast_le.mpr hk),ht⟩ (T.charge hb hn) hd

end
end SharpLN.LN.CellZeros

namespace SharpLN

theorem tuple_multiplicities_of_fibers (h : FiberDescent.FactoredFiberBound) :
    ∃ E, Primrec E ∧ LN.CellZeros.TupleEstimate E := by
  obtain ⟨E,hp,he⟩ := original_cell_multiplicities_of_fibers h
  exact ⟨_,hp.comp LN.CellZeros.jointFormat_primrec,LN.CellZeros.tuple_of_original he⟩

end SharpLN
