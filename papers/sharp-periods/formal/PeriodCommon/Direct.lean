module

public import PeriodCommon.Restricted
public import PeriodConverse.Language
public import PeriodIntrinsic.Branches
public import PeriodTemplates.Tree

@[expose] public section

/-!
# A simultaneous filtration for relative periods and parameter integrals
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Common

open scoped BigOperators

open SharpLN SharpLN.LN SharpLN.Filtration SharpPeriods.Boxes SharpPeriods.Converse Set Counts

variable {L B : Assignment} {G K : ℕ → ℕ}

attribute [local irreducible] upper periodFormat

/-- Sufficient unpriced inclusions. The first goes into the
analytic language. The second goes into the chosen reduct. -/
def Scope (L : Assignment) := InBox L ∧ Primitive L

theorem integral_scope (K : ℕ → ℕ) (hK : ∀ n, upper 255 n ≤ K n) : Scope (Templates.Integrals K) :=
  ⟨in_box (Templates.bounded_integrals hK),(integral_language K _).mp (fun _ _ h => h)⟩

theorem intrinsic_bounded {j : ℕ} (hK : ∀ n, upper (j+537) n ≤ K n) :
    Templates.Bounded (Cycles.Periods (Intrinsic.Given j) K) :=
  Templates.bounded_periods (fun _ _ _ n _ _ h => Elementary.price_enlarge h.price (hK n))

theorem intrinsic_included {j : ℕ} (h : Primitive L) :
    Included (Cycles.Periods (Intrinsic.Given j) K) L :=
  periods_included K (fun _ _ _ _ _ _ hZ => hZ.definable h.integrals)

theorem direct_bounded (hK : ∀ n, upper 542 n ≤ K n) :
    Templates.Bounded (Cycles.Periods Intrinsic.Presented K) :=
  Templates.bounded_periods (fun _ _ _ n _ _ h => Elementary.price_enlarge h.given.price (hK n))

theorem direct_included (h : Primitive L) : Included (Cycles.Periods Intrinsic.Presented K) L :=
  periods_included K (fun _ _ _ _ _ _ hZ => hZ.given.definable h.integrals)

theorem Sharp.integrals (h : Sharp L B G) (hL : Primitive L) (hp : Primrec K)
    (hk : ∀ n, upper 255 n ≤ K n) : Templates.Results B G K :=
  Templates.results h.structureTheorem hp hk
    (supported (Templates.bounded_integrals hk) (hL.integrals.include_templates K))

theorem Sharp.direct (h : Sharp L B G) (hL : Primitive L) (hk : ∀ n, upper 542 n ≤ K n) :
    Intrinsic.Estimates B G K :=
  Intrinsic.estimates h.structureTheorem hk (h.keep (direct_bounded hk) (direct_included hL))

theorem Sharp.intrinsic (h : Sharp L B G) (hL : Primitive L) {j : ℕ}
    (hk : ∀ n, upper (j+537) n ≤ K n) :
    ∀ n X F D, Cycles.Periods (Intrinsic.Given j) K n X F D → B n X F D :=
  h.keep (intrinsic_bounded hk) (intrinsic_included hL)

def Direct (B : Assignment) (G K : ℕ → ℕ) : Prop :=
  Templates.Results B G K ∧ Templates.TreeEstimates B G K ∧ Intrinsic.Estimates B G K ∧
    ∀ j, (∀ n, upper (j+537) n ≤ K n) →
      ∀ n X F D, Cycles.Periods (Intrinsic.Given j) K n X F D → B n X F D

theorem Sharp.results (h : Sharp L B G) (hL : Primitive L) (hp : Primrec K)
    (hk : ∀ n, upper 542 n ≤ K n) : Direct B G K := by
  have hi := h.integrals hL hp (fun n => (up (by decide : 255 ≤ 542)).trans (hk n))
  exact ⟨hi,hi.tree,h.direct hL hk,fun _ hj => h.intrinsic hL hj⟩

end SharpPeriods.Common
