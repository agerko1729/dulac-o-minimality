module

public import PeriodDiagram.Periods

@[expose] public section

/-!
# The period graph theorem for embedded finite diagrams
-/

noncomputable section

set_option autoImplicit false

namespace SharpPeriods.Diagram

open SharpLN.LN Boxes

def Claims : Prop :=
  (Volumes.IntegralBound (Counts.upper 252) →
    Conclusion Embedded (Counts.upper 538) ∧ Conclusion Embedded periodFormat) ∧
  (∀ L, Converse.Integrals L → Converse.Included (Periods Embedded periodFormat) L) ∧
  (∀ (G : Shape) (a k N : ℕ) (B : Bundle G (RealSpace a)) (T : Geometry B k N),
    T.Cover (Cycles.Size.height N 240) ∧
    ∀ t ∈ T.valid, (T.coords.node t).Spans k (Cycles.Size.height N 242) ∧
      ∀ ω : Forms T.coords, ω.Cocycle t k → ∃! v : (B.fiber t).H k → ℂ, ω.Evaluates t k v)

theorem verified : Claims :=
  ⟨fun h => ⟨periods_small h,periods h⟩,fun _ h => included h _,
    fun _ _ _ _ _ T => ⟨T.cover,fun t ht => ⟨T.spans t ht,T.pairing t ht⟩⟩⟩

end SharpPeriods.Diagram
