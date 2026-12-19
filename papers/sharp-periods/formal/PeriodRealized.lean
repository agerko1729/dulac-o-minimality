module

public import PeriodRealized.Estimates
public import PeriodRealized.Languages
public import PeriodCommon.Affine

@[expose] public section

/-!
# Quantitative sharpness for realized periods
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Realized

open scoped BigOperators

open SharpLN SharpLN.LN SharpLN.Filtration SharpPeriods.Boxes SharpPeriods.Converse Set

/-- The upper inclusion for an enlarged language is ordinary
definability. It requires no bound on gauges or resolutions.
The lower inclusion needs only the cyclic hypersurfaces. -/
theorem intermediate (K : ℕ → ℕ) (L : Assignment)
    (hlo : Included (Projective K) L) (hhi : Included L Leaves) : Conclusion L :=
  conclusion ((scope_iff K L).mpr ⟨hlo,hhi⟩)

def Claims : Prop :=
  (∀ K H n (X : Set (RealSpace n)), Def (Generators K) X ↔ Def (Templates.Integrals H) X) ∧
  ∀ K, Conclusion (Generators K) ∧ Conclusion (Projective K) ∧ Conclusion (Sphere.Generated K) ∧
    Conclusion (Templates.Integrals K) ∧
    ∀ L, Included (Projective K) L → Included L Leaves → Conclusion L

theorem verified : Claims :=
  ⟨same_sets,fun K => ⟨conclusion (scope_periods K),conclusion (scope_projective K),
    conclusion (Common.scope_affine K),conclusion (Common.scope_integrals K),intermediate K⟩⟩

end SharpPeriods.Realized
