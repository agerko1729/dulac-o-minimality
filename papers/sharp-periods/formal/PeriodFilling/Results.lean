module

public import PeriodFilling.Fiber

@[expose] public section

/-!
# Uniform polynomial filling for embedded semialgebraic spaces
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Filling

open SharpLN.LN Set MeasureTheory Boxes Cycles Cycles.Chains Cycles.Transport Cycles.Transport.Flags
open Triangulating (lin_comp)
open Elementary
open Volumes hiding Fits
open scoped Classical

open Triangulating (Frame)

/-- Common lists for fillings of ordinary singular boundaries,
with a polynomial dependence on semialgebraic degree. -/
structure Claims : Prop where
  primitive : Primrec₂ price
  monotone : ∀ {M D M' D'}, M ≤ M' → D ≤ D' → price M D ≤ price M' D'
  one_step : ∀ {M D t}, Counts.upper 12 (M+1) ≤ t → D ≤ t → price M D ≤ levelZero t
  atlas : ∀ {X : Type} [TopologicalSpace X] {m p : ℕ} {N : Budget} {F : Frame X m} {I : Type} [Fintype I],
    Low N p (· ∈ range F.map) → m ≤ N.dimension → ∀ P : I → Set X, Fits N p (Fintype.card I) →
    (∀ i, IsCompact (P i)) → (∀ i, Low N p (· ∈ F.map '' P i)) →
    ∃ A : Atlas N (p+64*m+21) F.map, ∀ i, A.Respects (P i)
  fill : ∀ {X : Type} [TopologicalSpace X] {m n M D : ℕ} {F : Frame X m},
    m ≤ M → n ≤ M → Signs (range F.map) D → ∀ S : Finset (Simp X n), S.card ≤ D → TestsFor F D S →
    ∃ T : Finset (Simp X (n+1)), T.card ≤ price M D ∧ TestsFor F (price M D) T ∧ Fillers S T
  fibers : ∀ {X : Type} [TopologicalSpace X] {a m n M D : ℕ} {F : Frame X m} {B : Bundle (RealSpace a) X},
    m ≤ M → n ≤ M → Signs (F.incidence B.locus) D → ∀ (t : RealSpace a) (S : Finset (Simp (B.space t) n)),
    S.card ≤ D → TestsFor (fiberFrame F B t) D S →
    ∃ T : Finset (Simp (B.space t) (n+1)), T.card ≤ price M D ∧ TestsFor (fiberFrame F B t) (price M D) T ∧
      Fillers S T

theorem filling_verified : Claims :=
  ⟨price_primrec,fun h₁ h₂ => price_mono h₁ h₂,fun h₁ h₂ => price_single h₁ h₂,
    @select,@bounded_fillers,@fiber_fillers⟩
end SharpPeriods.Filling
