module

public import PeriodElimination.Formula

@[expose] public section

/-!
# Seven iterations suffice for the real elimination threshold
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Elimination

open scoped BigOperators

open SharpLN.Delineation SharpPeriods.Height Finset SharpLN

variable {s N D : ℕ}

section

private theorem start {x : ℕ} (h : x ≤ s) : Within s 0 x := h

attribute [local irreducible] Within

theorem threshold_le (hs : 16 ≤ s) (hn : N ≤ s) (hd : D ≤ s) :
    Within s 7 (threshold N D) := by
  have H := start hs
  have H₁ : Within s 0 1 := H.down (by omega)
  have H₂ : Within s 0 2 := H.down (by omega)
  have H₄ : Within s 0 4 := H.down (by omega)
  have H₈ : Within s 0 8 := H.down (by omega)
  have H₁₀ : Within s 0 10 := H.down (by omega)
  have H₁₂ : Within s 0 12 := H.down (by omega)
  have P : Within s 2 (Delineation.price N D) := ((start hd).add H₂).pow (H₁₀.pow (start hn))
  have B : Within s 4 (4 * Delineation.price N D + 8) := (H₄.mul P).add H₈
  exact ((B.add (start hd)).pow (B.pow (H₁₂.mul (start hn)))).add H₁

end

theorem iterate_primrec (k : ℕ) : Primrec (levelZero^[k]) :=
  Primrec.nat_iterate (.const _) .id (levelZero_primrec.comp₂ .right)

end SharpPeriods.Elimination
