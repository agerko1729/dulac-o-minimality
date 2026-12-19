module

public import PeriodIntrinsic.Local

@[expose] public section

/-!
# Numerical bounds and reduct inclusion from local differential forms
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Intrinsic

open scoped BigOperators

open SharpLN.LN SharpPeriods.Boxes SharpPeriods.Cycles Set Counts SharpLN.Filtration

variable {a b m N j r : ℕ} {Z : Branch b a m N r} {L : Assignment}

theorem Given.price (h : Given j Z) : Z.Price (upper (j+537) N) := by
  obtain ⟨s,hs,hq⟩ := h.compared
  have hc := hq.price
  change Z.Price (chainCost (upper 252) (upper (j+245) N)) at hc
  apply Elementary.price_enlarge hc
  exact Elementary.chain_within 252 (Triangulating.fits_height N (j+245))

theorem Given.definable (h : Given j Z) (hl : Converse.Integrals L) : Converse.Def L Z.graph := by
  obtain ⟨_,_,hq⟩ := h.compared
  exact hq.definable hl

attribute [local irreducible] upper periodFormat

theorem periods {K : ℕ → ℕ} (hp : Primrec K) (hm : Monotone K)
    (hk : ∀ n, upper (j+537) n ≤ K n) : Conclusion (Given j) K := by
  refine conclusion hp hm (fun n => ?_) (fun _ _ _ N _ _ h => Elementary.price_enlarge h.price (hk N))
  exact (show n+1 ≤ 2^20+n by omega).trans ((Counts.initial (j+537) n).trans (hk n))

def Claims : Prop :=
  (∀ j, Conclusion (Given j) (upper (j+537)) ∧
    (j+537 ≤ 2^20 → Conclusion (Given j) periodFormat)) ∧
  ∀ L, Converse.Integrals L → ∀ j a b m N r (Z : Branch b a m N r), Given j Z → Converse.Def L Z.graph

theorem verified : Claims :=
  ⟨fun _ => ⟨periods (upper_pr _) (upper_mono _) (fun _ => le_rfl),fun h =>
    periods periodFormat_primrec periodFormat_mono (fun _ => Counts.budget (h.trans (Nat.le_add_right ..)))⟩,
   fun _ hl _ _ _ _ _ _ _ h => h.definable hl⟩

end SharpPeriods.Intrinsic
