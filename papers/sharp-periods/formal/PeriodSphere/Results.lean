module

public import PeriodSphere.Language
public import PeriodSphere.Flat
public import PeriodSphere.Points
public import PeriodSphere.Holomorphic
public import PeriodSphere.Sheets

@[expose] public section

/-!
# Smooth affine algebraic periods generate the semialgebraic integral language
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Sphere

open SharpLN.LN Set MeasureTheory Boxes Cycles Cycles.Chains Cycles.Transport
open scoped Classical Topology

open SharpLN.Filtration

/-- Algebraic properties of the morphisms from the cover to
the open quadric and to the whole parameter space. -/
def AlgebraicClaims :=
  ∀ a n q (P : System a n q),
    Algebra.Smooth (SlotRing a) P.CoverRing ∧ Algebra.Etale P.OpenRing P.CoverRing ∧
    Module.Finite P.OpenRing P.CoverRing ∧
    (∀ s x, P.system s x = 1 ↔ ∃! f : P.CoverRing →+* ℂ, Over s f ∧ P.values f = x) ∧
    (∀ s x, P.system s x = 1 → Function.Surjective (fderiv ℂ (P.system s) x)) ∧
    (∀ s y, (P.above s y).Finite ∧ (P.above s y).ncard = if y ∈ P.base s then 2^q else 0) ∧
    ∀ s (f : P.CoverRing →+* ℂ), Over s f →
      f (MvPolynomial.aeval P.asElement P.numerator) = P.scalar s (P.values f)

theorem algebraic_verified : AlgebraicClaims := by
  intro _ _ _ P
  exact ⟨P.smooth,P.etale,P.finite,P.complex_points,fun _ _ => P.submersion,P.fiber_count,
    fun _ _ hf => (P.eval_asElement hf P.numerator).trans (P.scalar_eq _ _).symm⟩

/-- An explicit absolute period on a semialgebraic open set.
The pairing uses ordinary singular homology with complex coefficients. -/
def PeriodClaims :=
  (∀ n, ∃ w : Orthant n → ℤ, (∀ i, w i = 1 ∨ w i = -1) ∧ chain n = ∑ i, (w i : ℂ) • atom (chart i)) ∧
  ∀ a n q (P : System a n q), IsOpen P.region ∧ IsOpen P.branch ∧ (∃ d, Volumes.Signs P.branch d) ∧
    (∀ s, Stokes.Agrees (P.bundle.locus s) (extDeriv (P.omega s)) 0) ∧
    (∀ s, ∃! L, Evaluates ∅ (incl (P.bundle.locus s)) (P.omega s) 0 L) ∧
    (∀ s : P.branch, Represents ∅ n (mapping (P.lift.mapAt s) n (chain n)) (P.cycle s) ∧
      P.pairing.value s.val (P.cycle s) = P.period (read s.val)) ∧
    (∀ s t (γ : Path s t) (hs : s ∈ P.branch) (ht : t ∈ P.branch), (∀ i, γ i ∈ P.branch) →
      P.bundle.Travels γ (singular n) (P.cycle ⟨s,hs⟩) (P.cycle ⟨t,ht⟩)) ∧
    (∃ N, Triangulating.Models (System.sourceFrame (n := n) (q := q)) P.bundle P.branch N) ∧
    ∀ s ∈ P.region, DifferentiableAt ℂ P.period s

theorem period_verified : PeriodClaims :=
  ⟨integer_weights,fun _ _ _ P => ⟨P.region_open,P.branch_open,P.branch_test,P.omega_closed,P.unique_pairing,
    fun s => ⟨P.lift.represents s,P.period_eq s⟩,fun _ _ γ hs ht hγ => P.travel γ hγ hs ht,P.subdivision,
    fun _ h => P.period_holomorphic h⟩⟩

def Claims :=
  AlgebraicClaims ∧ PeriodClaims ∧
  (∀ K L, Converse.Included (Generated K) L ↔ Converse.Integrals L) ∧
  (∀ K, Converse.Integrals (Generated K)) ∧
  ∀ K K' n (S : Set (RealSpace n)), (Converse.Def (Generated K) S ↔ Converse.Def (Templates.Integrals K') S) ∧
    (Converse.Def (Generated K) S ↔ Converse.Def (Periods Stokes.Given K') S) ∧
    (Converse.Def (Generated K) S ↔ Converse.Def (Periods Triangulating.Embedded K') S)

theorem verified : Claims :=
  ⟨algebraic_verified,period_verified,period_language,all_integrals,
    fun K K' n S => ⟨same_sets K K' n S,same_differential K K' n S,same_embedded K K' n S⟩⟩
end SharpPeriods.Sphere
