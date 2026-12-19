module

public import PeriodTemplates.Costs
public import PeriodCycles.Branch

@[expose] public section

/-!
# The integral language and permitted additions
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Templates

open scoped BigOperators

open SharpLN SharpLN.LN SharpLN.Filtration SharpPeriods.Boxes SharpPeriods.Volumes Set Counts

/-- A language may specify an entire class of period data or a
reduct selected from that class. -/
def Bounded (L : Assignment) : Prop :=
  ∀ n X F D, L n X F D → 1 ≤ D ∧ ∃ A ≤ F, ∃ k ≤ F, Psi n X A ((A+3)*(D+A+2)^cadExponent k)

def Together (L R : Assignment) : Assignment := fun n X F D => L n X F D ∨ R n X F D

theorem Bounded.together {L R : Assignment} (hl : Bounded L) (hr : Bounded R) :
    Bounded (Together L R) := fun _ _ _ _ h => h.elim (hl _ _ _ _) (hr _ _ _ _)

theorem Bounded.reduct {L R : Assignment} (hl : Bounded L) (hs : ∀ n X F D, R n X F D → L n X F D) :
    Bounded R := fun _ _ _ _ h => hl _ _ _ _ (hs _ _ _ _ h)

theorem Bounded.sharp {L : Assignment} (h : Bounded L) :
    Effective L ∧ ∃ B G, Reduct.Sharp L B G :=
  ⟨effective_of_presentations h,sharp_of_presentations h⟩

theorem bounded_periods {K : ℕ → ℕ} {C : Cycles.DataClass}
    (h : ∀ b a m N r (Z : Cycles.Branch b a m N r), C Z → Z.Price (K N)) :
    Bounded (Cycles.Periods C K) := by
  intro n X F D hZ
  cases hZ with
  | graph Z hz =>
    exact ⟨testBudget_pos _,_,le_max_left _ _,_,le_max_right _ _,h _ _ _ _ _ Z hz⟩

inductive Integrals (K : ℕ → ℕ) : Assignment
  | graph {b a m N r : ℕ} (Z : Family b a m N r) :
      Integrals K (b+1) Z.graph (max (K N) (b+a+r)) Z.degree
  | locus {b a m N r : ℕ} (Z : Family b a m N r) :
      Integrals K b Z.locus (max (K N) (b+a+r)) Z.degree

theorem bounded_integrals {K : ℕ → ℕ} (h : ∀ N, upper 255 N ≤ K N) : Bounded (Integrals K) := by
  intro n X F D hZ
  cases hZ with
  | graph Z =>
    exact ⟨testBudget_pos _,_,le_max_left _ _,_,le_max_right _ _,(Z.price (h _)).1⟩
  | locus Z =>
    exact ⟨testBudget_pos _,_,le_max_left _ _,_,le_max_right _ _,(Z.price (h _)).2⟩

end SharpPeriods.Templates
