module

public import SharpLN.SmoothProjection
public import SharpLN.SmoothSupport
public import SharpLN.OrdinaryTheorem

@[expose] public section

/-!
# The ordinary theorem from real decomposition and the fiber lemma

One-variable projection and smooth sign pieces supply both
the effective support and the projected pieces. The degree
in the original test system occurs only in the latter step.
-/

namespace SharpLN.SmoothSA

open FiberDescent Annular Ordinary

noncomputable section

set_option autoImplicit false

theorem ordinary_of_smooth {a : ℕ → ℕ} {e : ℕ → ℕ → ℕ}
    (ha : Primrec a) (hc : SmoothCover a) (he : Primrec₂ e) (hq : Eliminate e)
    (hf : FactoredFiberBound) : ∃ E, Primrec E ∧ OrdinaryEstimate E :=
  ordinary_of_tangency (tangencyCost_primrec ha he) (tangency_of_decomposition hc hq)
    (projectionExponent_primrec ha) (projections_of_smooth hc) hf

theorem products_of_smooth {a : ℕ → ℕ} {e : ℕ → ℕ → ℕ}
    (ha : Primrec a) (hc : SmoothCover a) (he : Primrec₂ e) (hq : Eliminate e)
    (hf : FactoredFiberBound) : ∃ E, Primrec E ∧ ProductEstimate E := by
  obtain ⟨E,hE,h⟩ := ordinary_of_smooth ha hc he hq hf
  exact product_of_ordinary hE h

end
end SharpLN.SmoothSA
