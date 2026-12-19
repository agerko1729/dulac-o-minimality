module

public import PeriodIntegral
public import PeriodTriangulation.Periods

@[expose] public section

/-!
# A common sharp filtration for transported integration pairings

The geometric input includes agreement of the pairing with simplex
integrals. The uniform format obtained here uses finite choice.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Triangulating

open SharpLN SharpLN.LN SharpLN.Filtration SharpPeriods.Boxes Cycles

def SharpClaims : Prop :=
  ∃ K : ℕ → ℕ, Monotone K ∧ (∀ N, N+1 ≤ K N) ∧
    (∀ b a m N r (Z : Branch b a m N r), Embedded Z → Z.Price (K N)) ∧
    Effective (Periods Embedded K) ∧
    ∃ B G, Reduct.Sharp (Periods Embedded K) B G ∧
      ∀ b a m N (Z : Branch b a m N 0), Embedded Z → B (b+m) Z.graph (K N) Z.degree

theorem sharp_verified : SharpClaims := by
  obtain ⟨W,_,_,hm,hI⟩ := Bridge.integrals_verified
  let K := format (Volumes.integralPrice W)
  have hx : ∀ n X F D, Periods Embedded K n X F D →
      1 ≤ D ∧ ∃ A ≤ F, ∃ k ≤ F, Psi n X A ((A+3) * (D+A+2)^cadExponent k) := by
    intro n X F D hZ
    cases hZ with
    | graph Z hz =>
      exact ⟨testBudget_pos _,_,le_max_left _ _,_,le_max_right _ _,hz.price hI⟩
  obtain ⟨B,G,hG⟩ := sharp_of_presentations hx
  refine ⟨K,format_mono hm,format_large _,fun _ _ _ _ _ _ hz => hz.price hI,
    effective_of_presentations hx,B,G,hG,?_⟩
  intro b a m N Z hZ
  have hb := hG.keep _ _ _ _ (Cost.atom (Periods.graph Z hZ))
  have he : b+a+0 ≤ K N := by
    have ht : N+1 ≤ K N := format_large _ N
    have := Z.dimension
    omega
  rwa [max_eq_left he] at hb

end SharpPeriods.Triangulating
