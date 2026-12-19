module

public import PeriodElimination.Power

@[expose] public section

/-!
# Twelve powers suffice at every projection level
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Elimination

open scoped BigOperators

open SharpLN.Delineation SharpPeriods.Height Finset

variable {u b d : ℕ} (h : Valid u b) (hd : 4*d+8 ≤ b)

attribute [local irreducible] cap

include h in
theorem Valid.initial (k : ℕ) {x : ℕ} (hx : x ≤ b) : x ≤ cap u b k :=
  hx.trans (h.grow k).le

include h hd

theorem lift_growth : liftSize d u ≤ cap u b 2 :=
  h.mul (h.add (h.lower 0) (h.initial 0 (by omega)))
    (h.pow (h.initial 0 (by omega)) (by omega))

theorem pair_growth : pairSize (d+1) (liftSize d u) ≤ cap u b 5 := by
  have hl := lift_growth h hd
  have hp := h.mul hl hl
  have hv := h.mul (h.initial 3 (x := 2*(d+1)+1) (by omega)) hp
  exact h.add hv (hl.trans (h.mono (by omega)))

theorem test_growth {a : ℕ} (ha : a ≤ cap u b 5) :
    testSize (2*(d+1)) a ≤ cap u b 11 := by
  let k := 2*(d+1)+1
  have hk : 2*k ≤ b := by unfold k; omega
  have hl := h.mul ha (h.initial 5 (x := k) (by omega))
  have hp := h.pow hl h.two
  have hv := h.mul (h.initial 7 hk) hp
  have hi := h.add hv (h.initial 8 (x := 1) (by omega))
  exact h.mul (h.factorial (k := 9) hk) (h.pow hi hk)

theorem project_growth : projection d u ≤ cap u b 12 :=
  h.add ((pair_growth h hd).trans (h.mono (by omega))) (test_growth h hd (pair_growth h hd))

theorem flat_growth : (d+2)*(liftSize d u) ≤ cap u b 12 :=
  (h.mul (h.initial 2 (by omega)) (lift_growth h hd)).trans (h.mono (by omega))

end SharpPeriods.Elimination
