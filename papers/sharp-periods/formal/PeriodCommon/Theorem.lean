module

public import PeriodCommon.Direct
public import PeriodCommon.Diagrams

@[expose] public section

/-!
# One sharp filtration for the three types of quantitative input
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Common

open scoped BigOperators

open SharpLN SharpLN.LN SharpLN.Filtration SharpPeriods.Boxes SharpPeriods.Converse Set Counts

variable {L B : Assignment} {G K : ℕ → ℕ}

attribute [local irreducible] upper periodFormat

def Results (B : Assignment) (G K : ℕ → ℕ) : Prop :=
  Direct B G K ∧ DiagramBounds B G K Diagram.Embedded

theorem Sharp.all (h : Sharp L B G) (hl : Primitive L) (hp : Primrec K) (hk : ∀ n, upper 542 n ≤ K n) :
    Results B G K :=
  ⟨h.results hl hp hk,h.embedded hl (fun n => (up (by decide : 538 ≤ 542)).trans (hk n))⟩

def Conclusion (L : Assignment) : Prop :=
  ∃ B G, Sharp L B G ∧ Results B G periodFormat ∧ Results B G (upper 542) ∧
    ∀ K, Primrec K → (∀ n, upper 542 n ≤ K n) → Results B G K

theorem Scope.conclusion (h : Scope L) : Conclusion L := by
  obtain ⟨B,G,hs⟩ := h.1.sharp
  exact ⟨B,G,hs,hs.all h.2 periodFormat_primrec (fun n => Counts.budget (by omega : 542 ≤ 2^20+n)),
    hs.all h.2 (upper_pr _) (fun _ => le_rfl),fun _ hp hk => hs.all h.2 hp hk⟩

def Claims : Prop :=
  Conclusion (Templates.Integrals periodFormat) ∧ ∀ L, Scope L → Conclusion L

theorem verified : Claims :=
  ⟨(integral_scope periodFormat (fun n => Counts.budget (by omega : 255 ≤ 2^20+n))).conclusion,
    fun _ h => h.conclusion⟩

end SharpPeriods.Common
