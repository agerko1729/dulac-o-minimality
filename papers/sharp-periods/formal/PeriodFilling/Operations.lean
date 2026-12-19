module

public import PeriodFilling.Cost
public import PeriodFilling.Transform

@[expose] public section

/-!
# Quantitative control of a subdivision and of composition
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Filling

open SharpLN.LN Set MeasureTheory Boxes Cycles Cycles.Chains Cycles.Transport Cycles.Transport.Flags
open Triangulating (lin_comp)
open Elementary
open Volumes hiding Fits
open scoped Classical

namespace Cost

variable {N : Budget} {p n m : ℕ} {α : Type} [Fintype α]
  {X : Type} [TopologicalSpace X] {u : X → Vector α}

theorem coned [Segments X] (hu : ∀ t x y, u (line t x y) = (1-t.val) • u x + t.val • u y)
    {c : Chain X n} (h : Cost N p u c) (hn : Short N (n+2)) (ha : Short N (Fintype.card α)) (a : X) :
    Cost N (p+11) u (coning a n c) :=
  push _ (h.count.widen (Nat.le_add_right _ _)) (fun _ hσ => priced_cone hu (h.test _ hσ) hn ha a)

theorem compose {σ : Simp X n} {d : Chain (Delta n) m} (h : Priced N p (u ∘ σ))
    (hd : Cost N p (coordinates n) d) (hn : Short N (n+1)) (hm : Short N (m+1))
    (ha : Short N (Fintype.card α)) : Cost N (p+5) u (mapping σ m d) :=
  push _ (hd.count.widen (Nat.le_add_right _ _)) (fun _ hτ => Priced.comp h (hd.test _ hτ) hm hn ha)

theorem acted {c : Chain X n} {d : Chain (Delta n) m} (hc : Cost N p u c)
    (hd : Cost N p (coordinates n) d) (hn : Short N (n+1)) (hm : Short N (m+1))
    (ha : Short N (Fintype.card α)) : Cost N (p+6) u (action d c) := by
  refine apply _ (hc.count.widen (show p ≤ p+5 by omega)) (fun σ hσ => ?_)
  rw [action_atom]
  exact compose (hc.test σ hσ) hd hn hm ha

theorem base (hn : Short N (n+1)) : Cost N (p+3) (coordinates n) (fundamental n) :=
  atom (flat_price (flat_id n) (hn.fits _))

theorem lateral {d : Chain (Delta n) m} (hd : Cost N p (coordinates n) d)
    (hn : Short N (n+2)) (hm : Short N (m+1)) :
    Cost N (p+9) (coordinates (n+1)) (sides n m d) := by
  have hh := hn.down (Nat.le_succ (n+1))
  rw [sides_apply]
  refine sum _ _ (p := p+8) (by simpa using hn.fits (p+8)) (fun i _ => ?_)
  exact (compose (front_price i hh) (hd.widen (show p ≤ p+3 by omega)) hh hm (by simpa using hn)).smul _

theorem mesh_bound (hn : Short N (n+1)) : Cost N (20*n+3) (coordinates n) (mesh n) := by
  induction n with
  | zero => exact base (p := 0) hn
  | succ n ih =>
    have hh := hn.down (Nat.le_succ (n+1))
    rw [mesh]
    have h := (ih hh).lateral hn hh
    exact (h.coned coordinates_line hn (by simpa using hn) _).widen (by omega)

end Cost
end SharpPeriods.Filling
