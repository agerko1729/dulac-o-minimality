module

public import PeriodFilling.Operations

@[expose] public section

/-!
# Graph estimates for the homotopy between subdivisions
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Filling

open SharpLN.LN Set MeasureTheory Boxes Cycles Cycles.Chains Cycles.Transport Cycles.Transport.Flags
open Triangulating (lin_comp)
open Elementary
open Volumes hiding Fits
open scoped Classical

variable {N : Budget} {p n : ℕ} {q : Standard}

def Regular (N : Budget) (p : ℕ) (q : Standard) (n : ℕ) : Prop :=
  ∀ j ≤ n, Cost N p (coordinates j) (q j)

theorem Regular.combined (h : Regular N p q n) (hn : Short N (n+1)) :
    Cost N (p+20*n+9) (coordinates n) (Filling.combined q n) := by
  have h₁ := (Cost.mesh_bound hn).widen (show 20*n+3 ≤ p+20*n+3 by omega)
  have h₂ := (h _ le_rfl).widen (show p ≤ p+20*n+3 by omega)
  exact h₁.acted h₂ hn hn (by simpa using hn)

theorem Regular.passage (h : Regular N p q n) (hn : Short N (n+2)) :
    Cost N (p+24*n+24) (coordinates n) (Filling.passage q n) := by
  induction n with
  | zero => exact Cost.zero
  | succ n ih =>
    have h₁ : Short N (n+2) := hn.down (Nat.le_succ _)
    have h₂ := (ih (fun j hj => h j hj.step) h₁).lateral h₁ h₁
    have h₃ := (Cost.base (p := p) h₁).widen (show p+3 ≤ p+20*(n+1)+9 by omega)
    have h₄ := (h₃.sub (h.combined h₁)).widen (show p+20*(n+1)+9+1 ≤ p+24*n+24+9 by omega)
    rw [Filling.passage]
    exact ((h₄.sub h₂).coned coordinates_line hn (by simpa using h₁) _).widen (by omega)
end SharpPeriods.Filling
