module

public import PeriodDiagramHomology.Continuations
public import PeriodDiagramAtlas

@[expose] public section

/-!
# Comparison for rational finite diagrams
-/

noncomputable section

set_option autoImplicit false

open SharpLN.LN Set
open scoped TensorProduct

namespace SharpPeriods.Diagram

variable {G : Shape} {a k N : ℕ} {B : Bundle G (RealSpace a)}

def Geometry.Comparison (T : Geometry B k N) (hr : G.Rational) : Prop :=
  (∀ t (ht : t ∈ T.valid),
    (∀ n, (T.maps.support ht).qBoundaries n ≤ (T.maps.support ht).qCycles n ∧
      Function.Bijective ((T.maps.support ht).compare n)) ∧
    ∀ (ω : Forms T.coords) (v : (B.fiber t).H k → ℂ), ω.Evaluates t k v →
      ∃ f : T.Tensor ht →ₗ[ℂ] ℂ,
        (∀ x, f x = v (T.conversion ht hr k x)) ∧
        ∀ (z : (T.maps.support ht).qCycles k) (c : ℂ),
          f (c ⊗ₜ[ℚ] (T.maps.support ht).qClass k z) = c * (ω.cochain t).total k z.val) ∧
  ∀ y z (hy : y ∈ T.valid) (hz : z ∈ T.valid) (γ : Path y z) (h : B.Joint γ),
    (B.pull γ h).Cancel → ∀ u v,
      T.AgreesOver hy hz γ h u v ↔ B.Travels γ k (T.conversion hy hr k u) (T.conversion hz hr k v)

theorem homology_verified (T : Geometry B k N) (hr : G.Rational) : T.Comparison hr :=
  ⟨fun _ ht => ⟨fun n => ⟨T.rational_complex ht hr n,(T.complexify ht hr n).bijective⟩,
    fun _ _ hv => T.tensor_pairing ht hr hv⟩,fun _ _ hy hz γ h hc => T.agrees_iff hr hy hz γ h hc⟩

end SharpPeriods.Diagram