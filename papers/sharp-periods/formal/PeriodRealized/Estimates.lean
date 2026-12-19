module

public import PeriodCommon.Languages
public import PeriodDiagramAtlas.Template

@[expose] public section

/-!
# The three period presentations and real integrals in a single filtration
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Realized

open scoped BigOperators

open SharpLN SharpLN.LN SharpLN.Filtration SharpPeriods.Boxes SharpPeriods.Converse Set Counts

variable {L B : Assignment} {G K : ℕ → ℕ}

attribute [local irreducible] upper periodFormat

theorem charted (hk : ∀ n, upper 630 n ≤ K n) : Common.Priced Diagram.Charted.Presented K :=
  fun _ _ _ n _ _ he => (he.cost Witness.integrals_verified).widen (hk n)

theorem given (h : Common.Sharp L B G) (hl : Primitive L) (j : ℕ)
    (hk : ∀ n, upper (j+625) n ≤ K n) :
    Common.DiagramBounds B G K (Diagram.Charted.Given j) := by
  apply h.diagrams
  · intro _ _ _ n _ _ he
    exact (he.cost Witness.integrals_verified).widen (hk n)
  · apply of_atoms
    intro n X F D hx
    cases hx with | graph Z he => exact he.definable hl.integrals

def Results (B : Assignment) (G K : ℕ → ℕ) : Prop :=
  Common.Results B G K ∧ Common.DiagramBounds B G K Diagram.Charted.Presented ∧
    ∀ j, (∀ n, upper (j+625) n ≤ K n) → Common.DiagramBounds B G K (Diagram.Charted.Given j)

theorem estimates (h : Common.Sharp L B G) (hl : Primitive L) (hp : Primrec K)
    (hk : ∀ n, upper 630 n ≤ K n) : Results B G K :=
  ⟨h.all hl hp (fun n => (up (by decide : 542 ≤ 630)).trans (hk n)),
    h.diagrams (charted hk) (Diagram.Charted.included hl.integrals K),given h hl⟩

/-- In particular, there is only one filtration and one component
exponent for all sizes, branch restrictions and classes. -/
def Conclusion (L : Assignment) : Prop :=
  ∃ B G, Common.Sharp L B G ∧ Results B G periodFormat ∧ Results B G (upper 630) ∧
    ∀ K, Primrec K → (∀ n, upper 630 n ≤ K n) → Results B G K

theorem conclusion (h : Common.Scope L) : Conclusion L := by
  obtain ⟨B,G,hs⟩ := h.1.sharp
  exact ⟨B,G,hs,estimates hs h.2 periodFormat_primrec (fun n => Counts.budget (by omega : 630 ≤ 2^20+n)),
    estimates hs h.2 (upper_pr _) (fun _ => le_rfl),fun _ hp hk => estimates hs h.2 hp hk⟩


end SharpPeriods.Realized
