module

public import PeriodSplit.Rational

@[expose] public section

/-!
# Nonvanishing specialization and the Frobenius criterion for rationality
-/

namespace SharpPeriods.Split

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

open Arithmetic

structure Claims : Prop where
  nonzero : ∀ (K : Type) [Field K] [CharZero K] (B : Subring K) (z : B), Generated B → z ≠ 0 →
    ∀ᶠ p : ℕ in atTop, p.Prime → ∃ (F : Type) (_ : Field F) (g : B →+* F), (p:F)=0 ∧ g z ≠ 0
  rational : ∀ (K : Type) [Field K] [CharZero K] (B : Subring K) (z : B), Generated B →
    (∀ᶠ p : ℕ in atTop, p.Prime → ∀ (F : Type) [Field F] (g : B →+* F), (p:F)=0 → (g z)^p=g z) →
      ∃ q : ℚ, (z:K)=(q:K)

theorem verified : Claims :=
  ⟨fun _ _ _ _ _ h h' => specialize h h',fun _ _ _ _ _ h h' => rational h h'⟩

end
end SharpPeriods.Split
