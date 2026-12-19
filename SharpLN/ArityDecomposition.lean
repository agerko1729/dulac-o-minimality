module

public import SharpLN.ArityStep
public import SharpLN.ArityControl
import all SharpLN.VerticalBounds

@[expose] public section

/-!
# Sharp cell decomposition from the cover criterion (§9.3)

The induction is simultaneous in all lower arities.
The length of the budget iteration depends only on
arity, which is bounded by the original input format.
-/

namespace SharpLN.Presentation.Arity

open LN Filtration

set_option autoImplicit false

noncomputable section

variable {R : Blocks} {A : Assignment} {H U V u v : ℕ → ℕ} {b y : ℕ}

theorem Control.ready (h : Control A R H U V) (hb : 2 ≤ b) (hby : b ≤ y) (n : ℕ) :
    Ready A H b y n (depth n) := by
  have hy := hb.trans hby
  induction n with
  | zero =>
    intro k hk f N X _ _ _
    have he : k = 0 := by omega
    subst k
    obtain ⟨P,hP⟩ := VerticalBounds.start (A := A) X
    exact ⟨1,Nat.one_le_pow _ _ (by omega),P,fun i => (hP i).enlarge (by omega) (by omega)⟩
  | succ n ih =>
    intro k hk f
    rcases lt_or_eq_of_le hk with hk | rfl
    · exact (ih k (by omega) f).mono hb hy (iter_mono H f (depth_mono (Nat.le_succ n)))
    · exact (h.next hb hby ih f).mono hb hy (iter_mono H f (depth_next n))

/-- The count uses the input family size. The format and
degree of each part are independent of that size. -/
theorem Control.sharp_cells (h : Control A R H U V) : CellBounds (Cost A) (total H) (total H) := by
  intro n N F D X hN hX
  have hn : n ≤ F := h.arity _ _ _ _ (hX ⟨0,hN⟩)
  have hr := h.ready (show 2 ≤ D+2 by omega) (show D+2 ≤ N+D+2 by omega) F n hn (F+1)
  have hp (b : ℕ) (hb : 2 ≤ b) : b ≤ b^(F+1) := by
    simpa only [pow_one] using power_le hb (show 1 ≤ F+1 by omega)
  apply hr N X hN (le_trans (by omega) (hp (N+D+2) (by omega)))
  exact fun i => (hX i).enlarge (by omega) (le_trans (by omega) (hp (D+2) (by omega)))

/-- A compact cover estimate and its local presentation
rules already imply effective sharp o-minimality with
sharp cylindrical cell decomposition. -/
theorem effective
    (h : LocalBounds (seeds (definableTable R)) (definableTable R) u v)
    (cov : CoverBounds (sources R) compress U V)
    (pu : Primrec u) (pv : Primrec v) (pU : Primrec U) (pV : Primrec V)
    (hu : Monotone u) (hv : Monotone v) (hU : Monotone U) (hV : Monotone V) : EffectiveLNExp := by
  obtain ⟨H,pH,hH⟩ := control_of_covers h cov pu pv pU pV hu hv hU hV
  have hp := total_primrec pH
  have hm := total_mono hH.mono
  exact regrade_of_decomposition (rules h (fun _ _ _ _ hx => hx.1)) hp hm hp hm hH.sharp_cells

end

end SharpLN.Presentation.Arity
