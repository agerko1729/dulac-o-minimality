module

public import PeriodCycles.Comparison
public import PeriodDomains.Consequences

@[expose] public section

/-!
# From a transported class to a period graph

The slot geometry is fixed before assembly. Only the cut
domain contributes to the varying degree, including when
it is given by a quantified formula.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Cycles

open SharpLN.LN Set MeasureTheory SharpLN SharpLN.Filtration Boxes
open SharpLN.SmoothSA (Pol)
open SharpLN.Delineation (ListBound)

variable {b a m N r A : ℕ}

/-- A scalar continuation on a parameter-and-slot relation.
The result can record any one or two real-linear components. -/
structure Branch (b a m N r : ℕ) where
  dimension : b+a+2 ≤ N
  coordinates : m ≤ 2
  Label : Type
  label : RealSpace (b+a) → Label
  domain : Set (RealSpace (b+a))
  tests : Finset (Pol (b+a+r))
  cuts : CutDomain tests domain label
  slots : Finset (Pol a)
  subdivision : ListBound slots N
  Space : Type
  [topology : TopologicalSpace Space]
  pairing : Pairing a Space
  out : Fin m → ℂ →L[ℝ] ℝ
  scalar : RealSpace (b+a) → ℂ
  continued : pairing.Continuation domain label scalar

attribute [instance] Branch.topology

namespace Branch

variable (Z : Branch b a m N r)

def value (z : RealSpace (b+a)) (i : Fin m) := Z.out i (Z.scalar z)

def graph := branchGraph Z.domain (fun z v => v = Z.value z)

def degree := testBudget Z.tests

def covers (y : RealSpace (b+a)) (W : Set (RealSpace a)) : Prop :=
  ∀ z ∈ branchPiece Z.domain Z.label Z.slots y, suffix z ∈ W

def Price (A : ℕ) : Prop :=
  Psi (b+m) Z.graph A ((A+3)*(Z.degree+A+2)^cadExponent (b+a+r))

theorem price (hA : N+1 ≤ A)
    (hR : ∀ y ∈ Z.domain, ∃ W, Z.covers y W ∧
      ∃ (q : ℕ) (g : Fin q → RealSpace a → ℂ), Nonempty (Comparison Z.pairing W g) ∧
        ∀ w : Fin q → ℂ, GraphOn W (fun t i => Z.out i (∑ j, w j * g j t)) (A-b) A) :
    Z.Price A := by
  have := Z.dimension
  exact branch_cost (by omega) (listBound_of_budget Z.tests) (Z.subdivision.mono (by omega))
    Z.coordinates (by omega) Z.cuts (pathwise Z.continued Z.out hR)

end Branch

/-- A class of geometric presentations. -/
abbrev DataClass := ∀ {b a m N r : ℕ}, Branch b a m N r → Prop

/-- Charge a graph its geometric format and the original
degree of the cut domain. -/
inductive Periods (C : DataClass) (K : ℕ → ℕ) : Assignment
  | graph {b a m N r : ℕ} (Z : Branch b a m N r) (h : C Z) :
      Periods C K (b+m) Z.graph (max (K N) (b+a+r)) Z.degree

def Conclusion (C : DataClass) (K : ℕ → ℕ) : Prop :=
  Primrec K ∧ Monotone K ∧ (∀ N, N+1 ≤ K N) ∧ Effective (Periods C K) ∧
  ∃ B G, Reduct.Sharp (Periods C K) B G ∧ Primrec (G ∘ K) ∧
    ∀ b a m N r (Z : Branch b a m N r), C Z →
      Z.Price (K N) ∧ B (b+m) Z.graph (max (K N) (b+a+r)) Z.degree ∧
      ∀ (p : Pol (b+m)) (d : ℕ), p.totalDegree ≤ d →
        b₀ (polynomialZeros Z.domain Z.value p) ≤
          (↑((Z.degree+d+2)^G (max (K N) (b+a+r))) : ℕ∞)

theorem conclusion {C : DataClass} {K : ℕ → ℕ} (hk : Primrec K) (hm : Monotone K)
    (hl : ∀ N, N+1 ≤ K N)
    (h : ∀ b a m N r (Z : Branch b a m N r), C Z → Z.Price (K N)) :
    Conclusion C K := by
  have hx : ∀ n X F D, Periods C K n X F D →
      1 ≤ D ∧ ∃ A ≤ F, ∃ k ≤ F, Psi n X A ((A+3) * (D+A+2)^cadExponent k) := by
    intro n X F D hZ
    cases hZ with
    | graph Z hc =>
      exact ⟨testBudget_pos _,_,le_max_left _ _,_,le_max_right _ _,h _ _ _ _ _ Z hc⟩
  obtain ⟨B,G,hG⟩ := sharp_of_presentations hx
  refine ⟨hk,hm,hl,effective_of_presentations hx,B,G,hG,hG.primitive.comp hk,?_⟩
  intro b a m N r Z hZ
  have hb := hG.keep _ _ _ _ (Cost.atom (Periods.graph Z hZ))
  exact ⟨h _ _ _ _ _ Z hZ,hb,fun p _ hd => polynomial_zero_bound hG hb p hd⟩

theorem Conclusion.unquantified {C : DataClass} {K : ℕ → ℕ} (h : Conclusion C K)
    {B : Assignment} {G : ℕ → ℕ} (hs : Reduct.Sharp (Periods C K) B G)
    (Z : Branch b a m N 0) (hZ : C Z) :
    B (b+m) Z.graph (K N) Z.degree ∧
      ∀ (p : Pol (b+m)) (d : ℕ), p.totalDegree ≤ d →
        b₀ (polynomialZeros Z.domain Z.value p) ≤ (↑((Z.degree+d+2)^G (K N)) : ℕ∞) := by
  have hb := hs.keep _ _ _ _ (Cost.atom (Periods.graph Z hZ))
  have hf := h.2.2.1 N
  have hd := Z.dimension
  rw [max_eq_left (by omega : b+a+0 ≤ K N)] at hb
  exact ⟨hb,fun p _ hp => polynomial_zero_bound hs hb p hp⟩

end SharpPeriods.Cycles
