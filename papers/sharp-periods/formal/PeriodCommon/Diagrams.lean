module

public import PeriodCommon.Restricted
public import PeriodDiagram.Periods
public import PeriodWitness.Theorem

@[expose] public section

/-!
# Numerical bounds for periods of embedded diagrams in the same reduct
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Common

open scoped BigOperators

open SharpLN SharpLN.LN SharpLN.Filtration SharpPeriods.Boxes SharpPeriods.Converse Set Counts

variable {L B : Assignment} {G K : ℕ → ℕ} {C : Diagram.DataClass}

def Priced (C : Diagram.DataClass) (K : ℕ → ℕ) :=
  ∀ b a m N r (Z : Diagram.Branch b a m N r), C Z → Z.Price (K N)

theorem Priced.bounded (h : Priced C K) : Templates.Bounded (Diagram.Periods C K) := by
  intro n X F D hx
  cases hx with
  | graph Z hz =>
    exact ⟨testBudget_pos _,_,le_max_left _ _,_,le_max_right _ _,h _ _ _ _ _ Z hz⟩

def DiagramBounds (B : Assignment) (G K : ℕ → ℕ) (C : Diagram.DataClass) : Prop :=
  ∀ b a m N r (Z : Diagram.Branch b a m N r), C Z →
    let F := max (K N) (b+a+r)
    Z.Price (K N) ∧ B (b+m) Z.graph F Z.degree ∧
      ∀ (p : RPoly (b+m)) (d : ℕ), p.totalDegree ≤ d →
        b₀ (polynomialZeros Z.domain Z.value p) ≤ (↑((Z.degree+d+2)^G F) : ℕ∞)

theorem Sharp.diagrams (h : Sharp L B G) (hp : Priced C K) (hi : Included (Diagram.Periods C K) L) :
    DiagramBounds B G K C := by
  intro b a m N r Z hz
  have hd := h.keep hp.bounded hi _ _ _ _ (.graph Z hz)
  exact ⟨hp _ _ _ _ _ _ hz,hd,fun p _ he => polynomial_zero_bound h.structureTheorem hd p he⟩

theorem DiagramBounds.unquantified {a b m N : ℕ} (h : DiagramBounds B G K C) (hk : N ≤ K N)
    (Z : Diagram.Branch b a m N 0) (hZ : C Z) :
    Psi (b+m) Z.graph (K N) ((K N+3)*(Z.degree+K N+2)^(1000^(b+a+2))) ∧
      B (b+m) Z.graph (K N) Z.degree ∧
      ∀ (p : RPoly (b+m)) (d : ℕ), p.totalDegree ≤ d →
        b₀ (polynomialZeros Z.domain Z.value p) ≤ (↑((Z.degree+d+2)^G (K N)) : ℕ∞) := by
  have hd := Z.dimension
  have hx := h _ _ _ _ _ _ hZ
  rw [max_eq_left (by omega : b+a+0 ≤ K N)] at hx
  exact hx

attribute [local irreducible] upper periodFormat

theorem embedded_diagrams (hk : ∀ n, upper 538 n ≤ K n) : Priced Diagram.Embedded K :=
  fun _ _ _ n _ _ he => (he.cost Witness.integrals_verified).widen (hk n)

theorem embedded_verified :
    Diagram.Conclusion Diagram.Embedded periodFormat ∧ Diagram.Conclusion Diagram.Embedded (upper 538) :=
  ⟨Diagram.periods Witness.integrals_verified,Diagram.periods_small Witness.integrals_verified⟩

theorem Sharp.embedded (h : Sharp L B G) (hl : Primitive L) (hk : ∀ n, upper 538 n ≤ K n) :
    DiagramBounds B G K Diagram.Embedded :=
  h.diagrams (embedded_diagrams hk) (Diagram.included hl.integrals K)

end SharpPeriods.Common
