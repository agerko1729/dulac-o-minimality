module

public import SharpPfaffian.Pfaffian.Selection
public import SharpPfaffian.Tower.Assignment

@[expose] public section

/-!
# The sharp LN–Pfaffian theorem

The first-order language includes every supported analytic witness.
The filtration charges these witnesses by their actual data.
A chosen family gets prescribed degree-one charges under the
uniform comparison in Theorem 1.1.
-/

set_option autoImplicit false

noncomputable section

namespace SharpLN.Pfaffian

open SharpLN.Extension SharpLN.LN SharpLN.Filtration SharpLN.Presentation Set


/-- The assignment is the filtration itself. Closure is at the
literal pairs of the polynomial, Boolean, projection and cylinder
rules. Both polynomial bounds have primitive-recursive coefficient lists. -/
structure Full (L B : Assignment) (E U : ℕ → ℕ) : Prop where
  componentRate : Primrec E
  componentMono : Monotone E
  cellRate : Primrec U
  cellMono : Monotone U
  componentPolynomial : Primrec (boundPolyCode ∘ E)
  cellPolynomial : Primrec (boundPolyCode ∘ U)
  arity : ∀ n X F D, B n X F D → n ≤ F
  zero : TrivialAtZero B
  closed : ∀ n X F D, Cost B n X F D → B n X F D
  exhaustive : ∀ n (X : Set (RealSpace n)), (∃ F D, B n X F D) ↔ DefinableIn L X
  generators : ∀ n X F D, L n X F D → B n X F D
  components : ∀ n X F D, B n X F D → b₀ X ≤ (↑((D+2)^E F) : ℕ∞)
  cells : ∀ n N F D (X : Fin N → Set (RealSpace n)), 0 < N → (∀ i, B n (X i) F D) →
    ∃ m ≤ (N+D+2)^E F, ∃ P : Partition X m, ∀ i,
      B n (P.part i) (U F) ((D+2)^E F) ∧ DefinableIn L (P.part i) ∧
        CellIn L (P.part i)

def General (L : Assignment) : Prop := ∃ B E U, Full L B E U

/-- A single tower over the LN base suffices. The rates are
jointly primitive recursive in the stage and the format. -/
def HasTower : Prop := ∃ A H, Primrec H ∧ Sharp LNGraphs A H ∧ Nonempty (Tower.System A)

/-- The stage and both costs must be bounded in the chosen
integer format, uniformly over the family. -/
def Prescribed (L : Assignment) : Prop :=
  ∀ A H, Sharp LNGraphs A H → ∀ (T : Tower.System A) (C : Tower.Family),
    (∀ n X k, C n X k → DefinableIn L X) → Tower.Bounded T C →
      ∃ B E U, Full L B E U ∧ ∀ n X k, C n X k → B n X (max 2 (max k n)) 1

def Selected (s : Selection) : Prop :=
  (∀ n (X : Set (RealSpace n)), (∃ F D, Chosen s n X F D) ↔ Named s X) ∧
    HasTower ∧ General (Chosen s) ∧ Prescribed (Chosen s)

/-- Theorem 1.1 for the original open cells. -/
def Claims : Prop := Selected original

/-- Arbitrary selections, and the larger language allowing all
open base-definable domains. -/
def Unrestricted : Prop :=
  (∀ s, Selected s) ∧
  (∀ n (X : Set (RealSpace n)), (∃ F D, Pfaffian.Atoms n X F D) ↔ Generator X) ∧
  General Pfaffian.Atoms ∧ Prescribed Pfaffian.Atoms


end SharpLN.Pfaffian
