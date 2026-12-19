module

public import PeriodLogic.Accumulate

@[expose] public section

/-!
# Constant depth for bounded finite sums and products
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Logic

open scoped BigOperators

open SharpLN.LN SharpPeriods.Height SharpPeriods.Boxes Finset

variable {ι : Type*} [Fintype ι] {n b d : ℕ}

def items (v : ι → ℂ) (j : ℕ) := if h : j < Fintype.card ι then
    v ((Fintype.equivFin ι).symm ⟨j,h⟩) else 0

theorem items_at (v : ι → ℂ) (i : Fin (Fintype.card ι)) :
    items v i = v ((Fintype.equivFin ι).symm i) := by simp [items,i.isLt]

theorem Term.items {v : RealSpace n → ι → ℂ} (hv : ∀ i, Term b d (fun x => v x i))
    {j : ℕ} (hj : j < Fintype.card ι) : Term b d (fun x => Logic.items (v x) j) := by
  simp only [Logic.items,dite_eq_left hj]
  exact hv _

theorem fold_sum (v : ℕ → ℂ) (k : ℕ) :
    fold (· + ·) 0 v k = ∑ i : Fin k, v i := by
  induction k with
  | zero => simp [fold]
  | succ k ih => rw [fold,ih,Fin.sum_univ_castSucc]; rfl

theorem sum_items (v : ι → ℂ) :
    fold (· + ·) 0 (items v) (Fintype.card ι) = ∑ i, v i := by
  rw [fold_sum]
  simp_rw [items_at]
  exact (Fintype.equivFin ι).symm.sum_comp v

theorem Term.sum {v : RealSpace n → ι → ℂ} (hb : 8 ≤ b) (hk : Fintype.card ι+1 ≤ b)
    (hv : ∀ i, Term b d (fun x => v x i)) : Term b (d+2) (fun x => ∑ i, v x i) := by
  simp_rw [← sum_items]
  exact Term.fold (fun u w => u.add w hb) (by omega) hk (Term.zero (by omega))
    (fun _ h => Term.items hv h)

theorem fold_prod (v : ℕ → ℂ) (k : ℕ) :
    fold (· * ·) 1 v k = ∏ i : Fin k, v i := by
  induction k with
  | zero => simp [fold]
  | succ k ih => rw [fold,ih,Fin.prod_univ_castSucc]; rfl

theorem prod_items (v : ι → ℂ) :
    fold (· * ·) 1 (items v) (Fintype.card ι) = ∏ i, v i := by
  rw [fold_prod]
  simp_rw [items_at]
  exact (Fintype.equivFin ι).symm.prod_comp v

theorem Term.prod {v : RealSpace n → ι → ℂ} (hb : 8 ≤ b) (hk : Fintype.card ι+1 ≤ b)
    (hv : ∀ i, Term b d (fun x => v x i)) : Term b (d+2) (fun x => ∏ i, v x i) := by
  simp_rw [← prod_items]
  exact Term.fold (fun u w => u.mul w hb) (by omega) hk (Term.one (by omega))
    (fun _ h => Term.items hv h)

end SharpPeriods.Logic
