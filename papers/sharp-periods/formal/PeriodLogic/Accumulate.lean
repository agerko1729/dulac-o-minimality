module

public import PeriodLogic.Arithmetic

@[expose] public section

/-!
# Quantifying all the partial values of a finite computation
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Logic

open scoped BigOperators

open SharpLN.LN SharpPeriods.Height SharpPeriods.Boxes Finset

variable {n k b d : ℕ}

/-- A left fold. Only the first k inputs are used. -/
def fold (F : ℂ → ℂ → ℂ) (a : ℂ) (v : ℕ → ℂ) : ℕ → ℂ
  | 0 => a
  | i+1 => F (fold F a v i) (v i)

theorem fold_eq (F : ℂ → ℂ → ℂ) (a : ℂ) (v : ℕ → ℂ) (k : ℕ) (w : ℂ) :
    fold F a v k = w ↔ ∃ y : Fin (k+1) → ℂ, a = y 0 ∧ y (Fin.last k) = w ∧
      ∀ i : Fin k, F (y i.castSucc) (v i) = y i.succ := by
  constructor
  · intro h
    exact ⟨fun i => fold F a v i,rfl,h,fun _ => rfl⟩
  · rintro ⟨y,h0,hw,hy⟩
    have hf (i : Fin (k+1)) : fold F a v i = y i := by
      induction i using Fin.induction with
      | zero => exact h0
      | succ i ih => exact (congrArg (fun z => F z (v i)) ih).trans (hy i)
    exact (hf (Fin.last k)).trans hw

theorem Term.fold {F : ℂ → ℂ → ℂ} {a : RealSpace n → ℂ} {v : RealSpace n → ℕ → ℂ}
    (hF : ∀ {m} {u w : RealSpace m → ℂ}, Term b d u → Term b d w →
      Term b (d+1) (fun x => F (u x) (w x)))
    (hb : 2 ≤ b) (hk : k+1 ≤ b) (ha : Term b d a) (hv : ∀ i < k, Term b d (fun x => v x i)) :
    Term b (d+2) (fun x => Logic.fold F (a x) (v x) k) := by
  constructor
  intro m r w hw
  simp_rw [fold_eq]
  apply Says.complexes (by simpa using hk)
  intro j s y hy
  apply Says.conj ((ha.graph (s ∘ r) (hy 0)).up (Nat.le_succ d))
  apply Says.conj ((hy (Fin.last k)).eq (hw.reindex s) hb)
  apply Says.every
  intro i
  exact (hF ((hy i.castSucc).term hb) ((hv i i.isLt).reindex (s ∘ r))).graph id (hy i.succ)

theorem fold_pow (z : ℂ) (k : ℕ) : fold (· * ·) 1 (fun _ => z) k = z^k := by
  induction k with
  | zero => simp [fold]
  | succ k ih => rw [fold,ih,pow_succ]

theorem Term.pow {v : RealSpace n → ℂ} (hv : Term b d v) (hb : 8 ≤ b) (hk : k+1 ≤ b) :
    Term b (d+2) (fun x => (v x)^k) := by
  simp_rw [← fold_pow]
  exact Term.fold (fun u w => u.mul w hb) (by omega) hk (Term.one (by omega)) (fun _ _ => hv)

end SharpPeriods.Logic
