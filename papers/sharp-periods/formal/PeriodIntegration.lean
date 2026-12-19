module

public import PeriodElementary.Periods
public import PeriodStokes.Periods
public import PeriodWitness.Theorem

@[expose] public section

/-!
# Uniform period bounds for relative forms and transported classes

The format uses 498 iterations of the elementary majorant. It also applies
to any pairing that computes the same chain integrals.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Stokes

open SharpLN.LN Boxes Cycles

attribute [local irreducible] Counts.upper periodFormat

theorem at_format {K : ℕ → ℕ} (hp : Primrec K) (hm : Monotone K)
    (hk : ∀ n, Counts.upper 498 n ≤ K n) :
    Conclusion Triangulating.Embedded K ∧ Conclusion Given K := by
  have hh := Elementary.periods_of Witness.integrals_verified hp hm hk
  refine ⟨hh,conclusion hp hm hh.2.2.1 ?_⟩
  exact fun _ _ _ N _ _ h =>
    Elementary.price_enlarge (Elementary.price h.embedded Witness.integrals_verified) (hk N)

def SharpClaims : Prop :=
  (Conclusion Triangulating.Embedded periodFormat ∧ Conclusion Given periodFormat) ∧
    (Conclusion Triangulating.Embedded (Counts.upper 498) ∧ Conclusion Given (Counts.upper 498))

theorem sharp_verified : SharpClaims :=
  ⟨at_format periodFormat_primrec periodFormat_mono (fun n => Counts.budget (by omega : 498 ≤ 2^20+n)),
    at_format (Counts.upper_pr _) (Counts.upper_mono _) (fun _ => le_rfl)⟩

end SharpPeriods.Stokes
