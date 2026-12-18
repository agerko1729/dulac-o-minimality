module

public import SharpLN.SmoothSemialgebraic
public import SharpLN.OrdinarySigns
public import SharpLN.OrdinaryCosts

@[expose] public section

/-!
# Eliminating a block of real variables

A common bound on the coordinate count and sign cost is
updated once per variable. This step needs no monotonicity
of the supplied elimination bound.
-/

namespace SharpLN.SmoothSA

open Set Function FiberDescent Ordinary

noncomputable section

set_option autoImplicit false

variable {m D : ℕ}

theorem complement_budget {α σ : Type*} {v : α → σ → ℝ} {X : Set α} (h : SignBudget v X D) :
    SignBudget v Xᶜ D := by
  obtain ⟨s,hn,hd,hs⟩ := h
  exact ⟨s,hn,hd,fun x y h => not_congr (hs x y h)⟩

theorem union_budget {α σ : Type*} {v : α → σ → ℝ} {X Y : Set α} {d : ℕ}
    (h : SignBudget v X D) (h' : SignBudget v Y d) : SignBudget v (X ∪ Y) (D+d) := by
  simpa only [← compl_union, compl_compl] using complement_budget (budget_inter (complement_budget h) (complement_budget h'))

def head (m k : ℕ) (z : Space (m+k)) : Space m := z ∘ Fin.castAdd k

def tail (m k : ℕ) (z : Space (m+k)) : Space k := z ∘ Fin.natAdd m

@[simp] theorem head_append (k : ℕ) (x : Space m) (y : Space k) : head m k (Fin.append x y) = x := by
  funext i
  simp [head]

@[simp] theorem tail_append (k : ℕ) (x : Space m) (y : Space k) : tail m k (Fin.append x y) = y := by
  funext i
  simp [tail]

theorem head_succ (k : ℕ) (z : Space (m+(k+1))) : head m (k+1) z = head m k (Fin.init z) := rfl

theorem project_eq (S : Set (Space (m+1))) : project S = Fin.init '' S := by
  ext x
  constructor
  · rintro ⟨t,ht⟩
    exact ⟨Fin.snoc x t,ht,by simp⟩
  · rintro ⟨z,hz,rfl⟩
    exact ⟨z (Fin.last m),by simpa using hz⟩

def advance (e : ℕ → ℕ → ℕ) (C : ℕ) := C + peak e C

theorem advance_primrec {e : ℕ → ℕ → ℕ} (he : Primrec₂ e) : Primrec (advance e) :=
  Primrec.nat_add.comp .id (peak_primrec he)

theorem advance_le (e : ℕ → ℕ → ℕ) (k C : ℕ) : C ≤ (advance e)^[k] C := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (Nat.le_add_right _ _)

theorem Eliminate.advance {e : ℕ → ℕ → ℕ} (he : Eliminate e) {C : ℕ}
    {S : Set (Space (m+1))} (h : SignBudget id S C) (hm : m ≤ C) :
    SignBudget id (project S) (SmoothSA.advance e C) :=
  budget_mono (he _ _ _ h) ((le_peak e (by omega) (by omega)).trans (Nat.le_add_left _ _))

theorem Eliminate.block {e : ℕ → ℕ → ℕ} (he : Eliminate e) (k : ℕ) {C : ℕ}
    {S : Set (Space (m+k))} (h : SignBudget id S C) (hm : m+k ≤ C) :
    SignBudget id (head m k '' S) ((SmoothSA.advance e)^[k] C) := by
  induction k generalizing C with
  | zero =>
    change SignBudget id (id '' S) C
    simpa using h
  | succ k ih =>
    have ha : m+k ≤ SmoothSA.advance e C := le_trans (by omega) (Nat.le_add_right _ _)
    have hp : SignBudget id (project (m := m+k) S) (SmoothSA.advance e C) :=
      he.advance h (by omega)
    rw [Function.iterate_succ_apply]
    have h' := ih hp ha
    rw [project_eq, image_image] at h'
    exact h'

end
end SharpLN.SmoothSA
