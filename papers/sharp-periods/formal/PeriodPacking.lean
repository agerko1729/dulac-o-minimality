module

public import PeriodPacking.Table
public import PeriodPacking.Projective

@[expose] public section

/-!
# Compactness and bounds for selecting logarithmic period charts
-/

namespace SharpPeriods.Packing

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

open SharpLN.LN Boxes AlgebraicChart Horizontal

/-- Compactness supplies an unspecified common scale. Once a numerical
scale is given the estimates on every chart and on the whole family are
primitive recursive. -/
structure Claims : Prop where
  local_bound : ∀ {n a l j r T : ℕ} {A : Affine n a} {B : Ordinary j r}
    {P : A.Model B l} {D : A.Disc}, Estimates P D T → P.Profile D (profileRate T)
  atlas : ∀ {n r d b : ℕ} {P : CPoly n} {B : Ordinary n r}, P ≠ 0 → P.totalDegree ≤ d →
    (∀ x ∈ B.base, MvPolynomial.eval x P ≠ 0) →
    (∀ A : Alteration.Projective.Atlas P, A.Small d →
      ∀ i x, x ∈ (A.W i).V.part → ∃ v : (sources A i).Window B, v.Shape b ∧ v.D.center = x) →
    ∃ t ≤ Alteration.Bounds.atlasRate n d, ∃ W : Fin t → RawChart n,
      (∀ i, (W i).Small (Alteration.Bounds.atlasRate n d)) ∧
      ∀ᶠ T : ℕ in atTop, CoversBy W B (fun _ v => v.Shape b) T
  bound : ∀ {j r k t T U b d : ℕ} {B : Ordinary j r}
    {W : Fin t → RawChart j} {I : Input k j d b},
    Covers W B T → 0<T → (∀ i, degreeBound (W i).map b) →
    MapsTo (baseMap I.map) I.source B.base → T+k+j+r+b+d+t ≤ U →
    ∃ t', ∃ A : Family B I t', A.Scale (rate U)
  effective : Primrec rate
  increasing : Monotone rate

theorem verified : Claims where
  local_bound := Estimates.profile
  atlas := projective
  bound := family
  effective := rate_pr
  increasing := rate_mono

end
end SharpPeriods.Packing
