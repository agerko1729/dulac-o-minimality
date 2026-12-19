module

public import PeriodSphere.Generators
public import PeriodConverse.Language

@[expose] public section

/-!
# The sets defined by smooth periods and by semialgebraic integrals
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Sphere

open SharpLN.LN Set MeasureTheory Boxes Cycles Cycles.Chains Cycles.Transport
open scoped Classical Topology

open SharpLN.Filtration Converse

variable {K K' : ℕ → ℕ} {L : Assignment}

/-- Changes in either pricing function have no effect on this
comparison of first-order definability. -/
theorem same_sets (K K' : ℕ → ℕ) (n : ℕ) (S : Set (RealSpace n)) :
    Def (Generated K) S ↔ Def (Templates.Integrals K') S :=
  ⟨(period_language K _).mpr ((integral_language K' _).mp (fun _ _ h => h)).integrals _ _,
    (all_integrals K).include_templates K' _ _⟩

theorem same_embedded (K K' : ℕ → ℕ) (n : ℕ) (S : Set (RealSpace n)) :
    Def (Generated K) S ↔ Def (Periods Triangulating.Embedded K') S :=
  ⟨(period_language K _).mpr ((embedded_language K' _).mp (fun _ _ h => h)) _ _,
    (all_integrals K).include_embedded K' _ _⟩

theorem same_differential (K K' : ℕ → ℕ) (n : ℕ) (S : Set (RealSpace n)) :
    Def (Generated K) S ↔ Def (Periods Stokes.Given K') S :=
  ⟨(period_language K _).mpr ((differential_language K' _).mp (fun _ _ h => h)) _ _,
    (differential_language K' _).mpr (all_integrals K) _ _⟩

theorem quantified (K : ℕ → ℕ) {k n N : ℕ} (A : RealSpace k → Set (RealSpace n))
    (w : RealSpace k → RealSpace n → ℝ) (q : SignFormula N (k+(n+1)))
    (hn : k+(n+1) ≤ N) (he : q.realize = Volumes.familyGraph A w) :
    Def (Generated K) (Volumes.graph (Volumes.convergence A w) (Volumes.value A w)) ∧
    Def (Generated K) (Volumes.convergence A w) :=
  (all_integrals K).quantified A w q hn he

/-- If the ambient differential periods have a sharp filtration,
that *same* filtration is exhaustive for the sphere expansion. -/
theorem same_filtration {B : Assignment} {G : ℕ → ℕ} (h : Reduct.Sharp (Periods Stokes.Given K) B G) :
    Reduct.Sharp (Generated K) B G := by
  refine sharp_relabel h ((differential_language K _).mpr (all_integrals K)) ?_
  intro _ _ _ _ he
  cases he with
  | graph Z hz => exact h.keep _ _ _ _ (Cost.atom (Periods.graph Z hz.given))
end SharpPeriods.Sphere
