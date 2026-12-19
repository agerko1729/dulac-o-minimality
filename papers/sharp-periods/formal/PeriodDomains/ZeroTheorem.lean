module

public import PeriodDomains.Consequences
public import PeriodDomains.Majorant
public import PeriodDomains.PointTransport

@[expose] public section

/-!
# Theorem 1.1 for transported degree-zero integrals

The family, form, coefficient relation and cut labels are input
data. Expression costs for the period are conclusions. With r
quantified variables the analytic format remains K(N), and the
sharp filtration uses the maximum of K(N) and b+a+r.
-/

set_option autoImplicit false

noncomputable section

open Set SharpLN SharpLN.LN SharpLN.Filtration
open SharpLN.SmoothSA (Pol)

namespace SharpPeriods.Boxes

variable {b a h m q N r : ℕ}

/-- Input for a zero-form pairing, with real coordinates for
the form and the scalar value. Only the domain uses the extra r
quantified real variables. The number of terms of the zero-cycle
and the size of its coefficients are unrestricted. -/
structure ZeroPeriod (b a h m q N r : ℕ) where
  dimension : b+a+2 ≤ N
  fiberDim : h ≤ N
  formDim : q ≤ N
  scalar : m ≤ 2
  Label : Type
  label : RealSpace (b+a) → Label
  domain : Set (RealSpace (b+a))
  tests : Finset (Pol (b+a+r))
  cuts : CutDomain tests domain label
  fiber : RealSpace a → Set (RealSpace h)
  form : RealSpace a → RealSpace h → RealSpace q
  template : TemplateBound (zeroFormGraph fiber form) N
  continuous : ContinuousForm domain fiber form
  closed : ∀ y ∈ domain, IsLocallyConstant (fun x : fiber (suffix y) => form (suffix y) x)
  period : RealSpace (b+a) → RealSpace m
  cycles : PointCycles domain label fiber form period

namespace ZeroPeriod

variable (Z : ZeroPeriod b a h m q N r)

def graph := branchGraph Z.domain (fun z v => v = Z.period z)

def degree := testBudget Z.tests

/-- Format obtained directly by counting sheets. -/
def format (_ : ZeroPeriod b a h m q N r) :=
  zeroPrice b a m q (((N+2)^N + 2)^cadExponent (a+q+h))

theorem format_le : Z.format ≤ periodFormat N := by
  have := Z.dimension
  have := Z.scalar
  exact zeroPrice_format (by omega) (by omega) (by omega) Z.formDim Z.fiberDim

theorem analytic {A : ℕ} (hA : Z.format ≤ A) :
    Psi (b+m) Z.graph A ((A+3) * (Z.degree+A+2)^cadExponent (b+a+r)) :=
  zero_form_cost (by omega) (listBound_of_budget Z.tests) Z.cuts Z.template.signBudget
    Z.continuous Z.closed Z.scalar Z.cycles hA

/-- A finite covering family with path-independent scalar
continuation produces a presentation. -/
theorem of_covering (hb : b+a+2 ≤ N) (hh : h ≤ N) (hq : q ≤ N) (hm : m ≤ 2)
    {ι : Type} (l : RealSpace (b+a) → ι) (U : Set (RealSpace (b+a))) (s : Finset (Pol (b+a+r)))
    (hU : CutDomain s U l) (X : RealSpace a → Set (RealSpace h))
    (ω : RealSpace a → RealSpace h → RealSpace q) (hT : TemplateBound (zeroFormGraph X ω) N)
    (hw : ContinuousForm U X ω) (hf : ∀ y ∈ U, (X (suffix y)).Finite)
    (hc : ∀ i, IsCoveringMap (familyProjection U l X i))
    (P : RealSpace (b+a) → RealSpace m) (hP : InitialPoints U l X ω P) :
    ∃ Z : ZeroPeriod b a h m q N r, Z.domain = U ∧ Z.tests = s ∧ Z.fiber = X ∧
      Z.form = ω ∧ Z.period = P :=
  ⟨⟨hb, hh, hq, hm, ι, l, U, s, hU, X, ω, hT, hw,
    fun y hy => locally_constant_finite _ (hf y hy), P, hP.cycles (covering_pointLifts hc)⟩,
    rfl, rfl, rfl, rfl, rfl⟩

end ZeroPeriod

/-- The ordered real field expanded by all specified degree-zero
integrals at their geometric input costs. -/
inductive ZeroPeriods : Assignment
  | graph {b a h m q N r : ℕ} (Z : ZeroPeriod b a h m q N r) :
      ZeroPeriods (b+m) Z.graph (max Z.format (b+a+r)) Z.degree

theorem zero_presentations {n F D : ℕ} {X : Set (RealSpace n)} (h : ZeroPeriods n X F D) :
    1 ≤ D ∧ ∃ A ≤ F, ∃ k ≤ F, Psi n X A ((A+3) * (D+A+2)^cadExponent k) := by
  cases h with
  | graph Z =>
    exact ⟨testBudget_pos _, Z.format, le_max_left _ _, _, le_max_right _ _, Z.analytic le_rfl⟩

theorem ZeroPeriod.sharp_cost {B : Assignment} {G : ℕ → ℕ} (H : Reduct.Sharp ZeroPeriods B G)
    (Z : ZeroPeriod b a h m q N r) :
    B (b+m) Z.graph (max (periodFormat N) (b+a+r)) Z.degree :=
  H.keep _ _ _ _ ((Cost.atom (ZeroPeriods.graph Z)).enlarge (max_le_max_right _ Z.format_le) le_rfl)

/-- The numerical statement, simultaneously in all templates and
all dimensions. A sharp decomposition uses the language generated
by the specified zero-period graphs only. -/
def ZeroClaims : Prop :=
  Primrec periodFormat ∧ Monotone periodFormat ∧ Effective ZeroPeriods ∧
  ∃ B G, Reduct.Sharp ZeroPeriods B G ∧ Primrec (G ∘ periodFormat) ∧
    ∀ b a h m q N r (Z : ZeroPeriod b a h m q N r),
      Psi (b+m) Z.graph (periodFormat N)
        ((periodFormat N+3) * (Z.degree+periodFormat N+2)^cadExponent (b+a+r)) ∧
      B (b+m) Z.graph (max (periodFormat N) (b+a+r)) Z.degree ∧
      ∀ (p : Pol (b+m)) (d : ℕ), p.totalDegree ≤ d →
        b₀ (polynomialZeros Z.domain Z.period p) ≤
          (↑((Z.degree+d+2)^G (max (periodFormat N) (b+a+r))) : ℕ∞)

theorem zero_periods_verified : ZeroClaims := by
  have he := effective_of_presentations (L := ZeroPeriods) (fun _ _ _ _ h => zero_presentations h)
  obtain ⟨B, G, hG⟩ := sharp_of_presentations (L := ZeroPeriods) (fun _ _ _ _ h => zero_presentations h)
  refine ⟨periodFormat_primrec, periodFormat_mono, he, B, G, hG, hG.primitive.comp periodFormat_primrec,
    fun _ _ _ _ _ _ _ Z => ⟨Z.analytic Z.format_le, Z.sharp_cost hG, fun p d hd => ?_⟩⟩
  exact polynomial_zero_bound hG (Z.sharp_cost hG) p hd

/-- Quantifier-free descriptions give exactly the format and
degree of the main theorem in the zero-form case. -/
theorem ZeroPeriod.unquantified {B : Assignment} {G : ℕ → ℕ} (H : Reduct.Sharp ZeroPeriods B G)
    (Z : ZeroPeriod b a h m q N 0) :
    B (b+m) Z.graph (periodFormat N) Z.degree ∧
      ∀ (p : Pol (b+m)) (d : ℕ), p.totalDegree ≤ d →
        b₀ (polynomialZeros Z.domain Z.period p) ≤ (↑((Z.degree+d+2)^G (periodFormat N)) : ℕ∞) := by
  have hz := Z.sharp_cost H
  have hf : b+a+0 ≤ periodFormat N := (by have := Z.dimension; omega : b+a+0 ≤ N) |>.trans
    (periodFormat_large N)
  rw [max_eq_left hf] at hz
  exact ⟨hz, fun p d hd => polynomial_zero_bound H hz p hd⟩

end SharpPeriods.Boxes
