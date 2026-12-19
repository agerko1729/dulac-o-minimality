module

public import PeriodDomains.Closed
public import PeriodDomains.ExactIntegral
public import PeriodDomains.ZeroTheorem

@[expose] public section

/-!
# Sharp bounds for exact relative one-form periods

Only the graph of the primitive minus the relative correction on
the boundary is charged as a template. The integration arcs and
their coefficients are unrestricted apart from regularity and
transport of the boundary class.
-/

set_option autoImplicit false

noncomputable section

open Set SharpLN SharpLN.LN SharpLN.Filtration
open SharpLN.SmoothSA (Pol)
open SharpPeriods.Boxes

namespace SharpPeriods.Relative

variable {b a h m k N r : ℕ} {ι : Type*}

private theorem scalar_sum (w : Fin k → ℝ) (f : Fin k → RealSpace m) :
    weighted (fun j i l => if i = l then w j else 0) f = ∑ j, w j • f j := by
  funext i
  simp [weighted, Finset.sum_apply, ite_mul]

/-- The boundary class is transported in the relative subspace.
The actual endpoint lists of two chains may differ by a boundary. -/
def BoundaryTransport (U : Set (RealSpace (b+a))) (l : RealSpace (b+a) → ι)
    (Z : RealSpace a → Set (RealSpace h)) (β : RealSpace (b+a) → RealSpace h →₀ ℝ) : Prop :=
  ∀ y ∈ U, ∃ k : ℕ, ∃ w : Fin k → ℝ, ∃ p : Fin k → RealSpace h,
    (∀ i, p i ∈ Z (suffix y)) ∧
    ∀ z (γ : Path y z), Admissible U l γ →
      ∃ t : Fin k → RealSpace h, ∃ g : ∀ i, Path (p i) (t i),
        (∀ i, Follows Z γ (g i)) ∧ Homologous (Z (suffix z)) (β z) (∑ i, Finsupp.single (t i) (w i))

/-- An exact relative period. The derivative of the correction
along the relative subspace must agree with the one-form there. -/
structure ExactPeriod (b a h m N r : ℕ) where
  dimension : b+a+2 ≤ N
  fiberDim : h ≤ N
  scalar : m ≤ 2
  Label : Type
  label : RealSpace (b+a) → Label
  domain : Set (RealSpace (b+a))
  tests : Finset (Pol (b+a+r))
  cuts : CutDomain tests domain label
  X : RealSpace a → Set (RealSpace h)
  Z : RealSpace a → Set (RealSpace h)
  subset : ∀ y ∈ domain, Z (suffix y) ⊆ X (suffix y)
  ω : RealSpace a → OneForm h m
  primitive : RealSpace a → RealSpace h → RealSpace m
  η : RealSpace a → RealSpace h → RealSpace m
  form_cont : ∀ y ∈ domain, ContinuousOn (ω (suffix y)) (X (suffix y))
  derivative : ∀ y ∈ domain, ∀ x ∈ X (suffix y),
    HasFDerivWithinAt (primitive (suffix y)) (ω (suffix y) x) (X (suffix y)) x
  template : TemplateBound (zeroFormGraph Z (primitive-η)) N
  continuous : ContinuousForm domain Z (primitive-η)
  correction : ∀ y ∈ domain, ∀ x ∈ Z (suffix y),
    HasFDerivWithinAt (η (suffix y)) (ω (suffix y) x) (Z (suffix y)) x
  chain : RealSpace (b+a) → OneChain h
  regular : ∀ y ∈ domain, (chain y).regular (X (suffix y))
  transport : BoundaryTransport domain label Z (fun y => (chain y).boundary)

namespace ExactPeriod

variable (T : ExactPeriod b a h m N r)

def value (y : RealSpace (b+a)) : RealSpace m :=
  (T.chain y).integral (T.ω (suffix y)) (T.η (suffix y))

def graph := branchGraph T.domain (fun y v => v = T.value y)

theorem integrable (y) (hy : y ∈ T.domain) (i) :
    CurveIntegrable (T.ω (suffix y)) ((T.chain y).arc i) :=
  ((T.chain y).integral_exact (T.η (suffix y)) (T.form_cont y hy) (T.derivative y hy)
    (T.regular y hy)).1 i

theorem closed (y) (hy : y ∈ T.domain) :
    IsLocallyConstant (fun x : T.Z (suffix y) => (T.primitive-T.η) (suffix y) x) :=
  closed_relative_form T.template.signBudget (suffix y) (T.subset y hy)
    (T.ω (suffix y)) (T.derivative y hy) (T.correction y hy)

theorem point_cycles : PointCycles T.domain T.label T.Z (T.primitive-T.η) T.value := by
  intro y hy
  obtain ⟨k, w, p, hp, ht⟩ := T.transport y hy
  refine ⟨k, fun j i l => if i = l then w j else 0, p, hp, fun z γ hγ => ?_⟩
  obtain ⟨t, g, hg, hβ⟩ := ht z γ hγ
  have hz : z ∈ T.domain := by simpa using (hγ 1).1
  have he := ((T.chain z).integral_exact (T.η (suffix z)) (T.form_cont z hz)
    (T.derivative z hz) (T.regular z hz)).2
  have hval : T.value z = Finsupp.linearCombination ℝ ((T.primitive-T.η) (suffix z))
      (∑ i, Finsupp.single (t i) (w i)) := he.trans (hβ.pair (T.closed z hz))
  refine ⟨fun i u => g i u, fun i => ⟨(g i).continuous, (g i).source, hg i⟩, ?_⟩
  simp only [hval, map_sum, Finsupp.linearCombination_single, Path.target, scalar_sum]

/-- Same coefficient graph, same value and same charged degree.
The template counts only the restricted primitive and correction. -/
def toZero : ZeroPeriod b a h m m N r where
  dimension := T.dimension
  fiberDim := T.fiberDim
  formDim := by have := T.scalar; have := T.dimension; omega
  scalar := T.scalar
  Label := T.Label
  label := T.label
  domain := T.domain
  tests := T.tests
  cuts := T.cuts
  fiber := T.Z
  form := T.primitive-T.η
  template := T.template
  continuous := T.continuous
  closed := T.closed
  period := T.value
  cycles := T.point_cycles

end ExactPeriod

/-- These are integrals in Mathlib's curve-integral convention.
One sharp filtration simultaneously retains the degree-zero costs
and the exact relative period costs. -/
def ExactClaims : Prop :=
  ∃ B G, Reduct.Sharp ZeroPeriods B G ∧ Primrec (G ∘ periodFormat) ∧
    ∀ b a h m N r (T : ExactPeriod b a h m N r),
      (∀ y ∈ T.domain, ∀ i, CurveIntegrable (T.ω (suffix y)) ((T.chain y).arc i)) ∧
      Psi (b+m) T.graph (periodFormat N)
        ((periodFormat N+3) * (testBudget T.tests+periodFormat N+2)^cadExponent (b+a+r)) ∧
      B (b+m) T.graph (max (periodFormat N) (b+a+r)) (testBudget T.tests) ∧
      ∀ (p : Pol (b+m)) (d : ℕ), p.totalDegree ≤ d →
        b₀ (polynomialZeros T.domain T.value p) ≤
          (↑((testBudget T.tests+d+2)^G (max (periodFormat N) (b+a+r))) : ℕ∞)

theorem exact_periods_verified : ExactClaims := by
  obtain ⟨_, _, _, B, G, hG, hp, he⟩ := zero_periods_verified
  exact ⟨B, G, hG, hp, fun _ _ _ _ _ _ T => ⟨T.integrable, he _ _ _ _ _ _ _ T.toZero⟩⟩

end SharpPeriods.Relative
