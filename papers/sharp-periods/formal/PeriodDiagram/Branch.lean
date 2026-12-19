module

public import PeriodDiagram.Specialize
public import PeriodDomains.Fibers
public import PeriodDomains.Consequences

@[expose] public section

/-!
# Scalar continuation for finite diagrams

We allow monodromy of the class. Classes reached by a
finite sequence of paths from the initial class need only
give the same scalar at their common endpoint.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Diagram

open SharpLN.LN Set MeasureTheory CategoryTheory Boxes

variable {b a : ℕ}

/-- A family of finite diagrams and its fiberwise pairing. -/
structure Pairing (a : ℕ) where
  shape : Shape
  bundle : Bundle shape (RealSpace a)
  dimension : ℕ
  value : ∀ t, (bundle.fiber t).H dimension → ℂ

namespace Pairing

variable (L : Pairing a) {ι : Type*} (U : Set (RealSpace (b+a))) (l : RealSpace (b+a) → ι)

abbrev cycle (y : RealSpace (b+a)) := (L.bundle.fiber (suffix y)).H L.dimension

def Allowed {y z : RealSpace (b+a)} (γ : Path y z) : Prop :=
  ∀ i, γ i ∈ U ∧ l (γ i) = l y

def Follows {y z : RealSpace (b+a)} (γ : Path y z) (c : L.cycle y) (c' : L.cycle z) : Prop :=
  L.bundle.Travels (γ.map continuous_suffix) L.dimension c c'

/-- Transport a total homology class along the successive
paths of a piecewise continuation. -/
inductive Reached (y : RealSpace (b+a)) (c : L.cycle y) :
    (z : RealSpace (b+a)) → L.cycle z → Prop
  | start : Reached y c y c
  | step {z w} {d : L.cycle z} {e : L.cycle w} (h : Reached y c z d)
      (γ : Path z w) (hγ : Allowed U l γ) (hc : L.Follows γ d e) : Reached y c w e

/-- Existence of continuation. -/
def Lifts : Prop :=
  ∀ y z (γ : Path y z), Allowed U l γ → ∀ c : L.cycle y, ∃ c', L.Follows γ c c'

/-- One initial class on each branch. The scalar pairing,
unlike the transported class itself, is independent of the
choice of path. -/
def Initial (f : RealSpace (b+a) → ℂ) : Prop :=
  ∀ z ∈ U, ∃ y ∈ U, (∃ γ : Path y z, Allowed U l γ) ∧
    ∃ c : L.cycle y, ∀ w d, L.Reached U l y c w d → L.value (suffix w) d = f w

/-- Local choice of a class whose continuations give the
prescribed scalar. -/
def Continuation (f : RealSpace (b+a) → ℂ) : Prop :=
  ∀ y ∈ U, ∃ c : L.cycle y, ∀ z (γ : Path y z), Allowed U l γ →
    ∃ d, L.Follows γ c d ∧ L.value (suffix z) d = f z

variable {L U l} {f : RealSpace (b+a) → ℂ}

theorem Initial.continuation (h : L.Initial U l f) (hl : L.Lifts U l) : L.Continuation U l f := by
  intro y hy
  obtain ⟨w,_,⟨γ,hγ⟩,e,he⟩ := h y hy
  obtain ⟨c,hc⟩ := hl w y γ hγ e
  refine ⟨c,fun z path hp => ?_⟩
  obtain ⟨d,hd⟩ := hl y z path hp c
  exact ⟨d,hd,he z d ((Reached.start.step γ hγ hc).step path hp hd)⟩

/-- Arbitrary flat sections supply continuation as well. -/
theorem flat_continuation (c : ∀ y, L.cycle y)
    (hc : ∀ y z (γ : Path y z), Allowed U l γ → L.Follows γ (c y) (c z))
    (hv : ∀ y ∈ U, L.value (suffix y) (c y) = f y) :
    L.Continuation U l f := by
  intro y _
  refine ⟨c y,fun z γ hγ => ⟨c z,hc y z γ hγ,hv z ?_⟩⟩
  simpa using (hγ 1).1

end Pairing

end SharpPeriods.Diagram


end

/-!
## Graphs of scalar periods on finite diagrams

The slot geometry is fixed before assembly. Only the cut
domain contributes to the varying degree, including when
it is given by a quantified formula.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Diagram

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
  pairing : Pairing a
  out : Fin m → ℂ →L[ℝ] ℝ
  scalar : RealSpace (b+a) → ℂ
  continued : pairing.Continuation domain label scalar

namespace Branch

variable (Z : Branch b a m N r)

def value (z : RealSpace (b+a)) (i : Fin m) := Z.out i (Z.scalar z)

def graph := branchGraph Z.domain (fun z v => v = Z.value z)

def degree := testBudget Z.tests

def covers (s : Finset (Pol a)) (y : RealSpace (b+a)) (W : Set (RealSpace a)) : Prop :=
  ∀ z ∈ branchPiece Z.domain Z.label s y, suffix z ∈ W

def Price (A : ℕ) : Prop :=
  Psi (b+m) Z.graph A ((A+3)*(Z.degree+A+2)^cadExponent (b+a+r))

theorem price (hA : N+1 ≤ A) {s : Finset (Pol a)} (hs : ListBound s A)
    (hp : Pathwise A Z.domain Z.label s (fun z v => v = Z.value z)) : Z.Price A := by
  have := Z.dimension
  exact branch_cost (by omega) (listBound_of_budget Z.tests) hs Z.coordinates (by omega) Z.cuts hp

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

end SharpPeriods.Diagram
