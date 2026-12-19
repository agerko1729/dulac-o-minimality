module

public import PeriodStokes.Periods

@[expose] public section

/-!
# The semialgebraic Stokes and relative integration theorems
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Stokes

open SharpLN.LN Set MeasureTheory Cycles Volumes Filter
open scoped Topology

open Chains Transport Triangulating

def StokesClaims : Prop :=
  ∀ (n m d : ℕ) (f : RealSpace (n+1) → RealSpace m) (ω : RealSpace m → Form n m ℂ),
    Signs (mapGraph (simplex (n+1)) f) d → ContinuousOn f (simplex (n+1)) →
    (∀ x ∈ simplex (n+1), ContDiffAt ℝ 1 ω (f x)) →
    simplexIntegral f (extDeriv ω) = simplexIntegral (f ∘ top 0) ω -
      ∑ i : Fin (n+1), Stokes.sign i • simplexIntegral (f ∘ bottom i) ω

theorem stokes_verified : StokesClaims := fun _ _ _ _ _ => simplex_stokes

def HomologyClaims : Prop :=
  ∀ (a m N : ℕ) (X : Type) (_ : TopologicalSpace X) (B : Bundle (RealSpace a) X)
    (F : Frame X m) (t : RealSpace a), Signs (F.incidence B.locus) N →
    Signs (F.incidence B.boundary) N → IsClosed (relativePart B t) →
    ∀ n, (∀ v : H (relativePart B t) n, ∃ c ∈ supports (tame (F.fiber B t) n),
      Represents (relativePart B t) n c v) ∧
    (∀ c ∈ supports (tame (F.fiber B t) n), residue (relativePart B t) n c = 0 ↔
      ∃ b ∈ supports (tame (F.fiber B t) (n+1)),
        c - boundary (B.space t) n b ∈ supports (within (relativePart B t) n)) ∧
    ∀ (ω : RealSpace m → Form n m ℂ) (η : RealSpace m → Form n.pred m ℂ),
      ClosedPair (relativePart B t) (F.fiber B t) ω η →
      ∃! L, Evaluates (relativePart B t) (F.fiber B t) ω η L

theorem homology_verified : HomologyClaims :=
  fun _ _ _ _ _ _ _ _ hs hz hc _ => ⟨tame_represents hs hz hc,fun _ h => tame_kernel hs hz hc h,
    fun _ _ => integration_pairing hs hz hc⟩

end SharpPeriods.Stokes
