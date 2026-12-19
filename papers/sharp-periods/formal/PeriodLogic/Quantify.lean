module

public import PeriodLogic.Real

@[expose] public section

/-!
# Bounded formulas for real quantification and uniqueness
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Logic

open scoped BigOperators

open SharpLN.LN SharpPeriods.Height SharpPeriods.Boxes Finset

variable {n b d : ℕ} {P : RealSpace n → ℝ → Prop}

theorem Says.real (hb : 1 ≤ b)
    (h : ∀ {m} (r : Fin n → Fin m) (f : RealSpace m → ℝ), Written 1 f →
      Says b d (fun x => P (x ∘ r) (f x))) :
    Says b (d+1) (fun x => ∃ y, P x y) := by
  intro N hN
  rw [Nat.mul_succ] at hN
  have hi := h Fin.castSucc _ (Written.coord (Fin.last n))
  have hh := Express.ex (by omega : n < N) (hi N (by omega))
  refine hh.iff fun x => ?_
  have he (y : ℝ) : Fin.snoc x y ∘ Fin.castSucc = x := funext fun i => by simp
  simp only [he,Fin.snoc_last]

theorem Says.allReal (hb : 1 ≤ b)
    (h : ∀ {m} (r : Fin n → Fin m) (f : RealSpace m → ℝ), Written 1 f →
      Says b d (fun x => P (x ∘ r) (f x))) :
    Says b (d+1) (fun x => ∀ y, P x y) :=
  (Says.real (P := fun x y => ¬ P x y) hb fun r f hf => (h r f hf).neg).neg.iff fun _ => by simp

variable {ι : Type*} [Fintype ι] {Q : RealSpace n → (ι → ℂ) → Prop}

theorem Says.uniqueComplexes (hb : 2 ≤ b) (hc : Fintype.card ι ≤ b)
    (h : ∀ {m} (r : Fin n → Fin m) (f : RealSpace m → ι → ℂ),
      (∀ i, Name (fun x => f x i)) → Says b d (fun x => Q (x ∘ r) (f x))) :
    Says b (d+2) (fun x => ∃! y, Q x y) := by
  apply Says.complexes hc
  intro m r f hf
  apply Says.conj ((h r f hf).up (Nat.le_succ d))
  apply Says.allComplexes hc
  intro k s g hg
  apply Says.imp (h (s ∘ r) g hg)
  exact (Says.every fun i => (hg i).eq ((hf i).reindex s) hb).iff fun _ => funext_iff.symm

end SharpPeriods.Logic
