module

public import PeriodCommon.Theorem

@[expose] public section

/-!
# The exact reduct can be selected by unpriced inclusions
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Common

open scoped BigOperators

open SharpLN SharpLN.LN SharpLN.Filtration SharpPeriods.Boxes SharpPeriods.Converse Set Counts

variable {L M R : Assignment}

theorem in_box_iff (L : Assignment) : InBox L ↔ Included L Leaves := by
  constructor
  · intro h
    refine of_atoms fun n X F D hX => ?_
    obtain ⟨f,d,hc⟩ := h n X F D hX
    exact Language.definable_of_cost hc
  · exact fun h _ X _ _ he => (Language.definable_iff X).mp (h.atom he)

theorem scope_iff (L : Assignment) : Scope L ↔ Included Moments L ∧ Included L Leaves := by
  rw [Scope,in_box_iff,moment_language,and_comm]

theorem Scope.between (h : Scope L) (h' : Scope R) (hL : Included L M) (hR : Included M R) : Scope M :=
  (scope_iff M).mpr ⟨((scope_iff L).mp h).1.trans hL,hR.trans ((scope_iff R).mp h').2⟩

theorem Scope.of_equivalent (h : Scope L) (he : Included L M) (he' : Included M L) : Scope M :=
  h.between h he he'

theorem Scope.together (h : Scope L) (h' : InBox M) : Scope (Templates.Together L M) := by
  have he : Included L (Templates.Together L M) := of_atoms fun _ _ _ _ hx =>
    Language.definable_of_cost (Cost.atom (Or.inl hx))
  exact ⟨fun _ _ _ _ hx => hx.elim (h.1 _ _ _ _) (h' _ _ _ _),
    (moment_language _).mp (((moment_language _).mpr h.2).trans he)⟩

theorem scope_integrals (K : ℕ → ℕ) : Scope (Templates.Integrals K) := by
  let P := Templates.Integrals periodFormat
  have hp : Scope P := integral_scope periodFormat (fun n => Counts.budget (by omega : 255 ≤ 2^20+n))
  have hi := (integral_language K _).mp (show Included (Templates.Integrals K) (Templates.Integrals K)
    from fun _ _ h => h)
  exact hp.of_equivalent ((integral_language _ _).mpr hi) ((integral_language _ _).mpr hp.2)

theorem scope_moments : Scope Moments :=
  (scope_integrals periodFormat).of_equivalent
    (fun n X => (same_sets periodFormat n X).mpr) (fun n X => (same_sets periodFormat n X).mp)

theorem moments : Conclusion Moments := scope_moments.conclusion

end SharpPeriods.Common
