module

public import SharpLN.SmoothOrdinary
public import SharpLN.PolynomialPatches
public import SharpLN.OriginalTests
public import SharpLN.MarginDecomposition

/-!
# From the fiber lemma to the LN exponential estimates

The ordinary and annular regular-zero estimates use the
all-dimensional fiber lemma. For the entire first-order
structure we also need uniform compatible covers of the
compact presentations. No Pfaffian format enters.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN

open FiberDescent Delineation Annular Presentation Filtration

noncomputable section

theorem ordinary_of_fibers (hf : FactoredFiberBound) :
    ∃ E, Primrec E ∧ OrdinaryEstimate E :=
  SmoothSA.ordinary_of_smooth patchExponent_primrec smoothCover
    projectionPrice_primrec eliminate hf

theorem annular_of_fibers (hf : FactoredFiberBound) :
    ∃ E, Primrec E ∧ ProductEstimate E := by
  obtain ⟨E,hE,h⟩ := ordinary_of_fibers hf
  exact product_of_ordinary hE h

theorem sources_of_fibers (hf : FactoredFiberBound) :
    ∃ E, Primrec E ∧ Monotone E ∧ SourceEstimate MarginBlocks E := by
  obtain ⟨E,hE,h⟩ := ordinary_of_fibers hf
  exact margin_sources_of_ordinary hE h

/-- Both geometric hypotheses are explicit in the theorem type. -/
theorem effective_of_fibers_and_covers (hf : FactoredFiberBound)
    {U V : ℕ → ℕ} (hU : Primrec U) (hV : Primrec V) (mU : Monotone U) (mV : Monotone V)
    (hc : CoverBounds (sources MarginBlocks) compress U V) : EffectiveLNExp := by
  obtain ⟨E,hE,mE,h⟩ := sources_of_fibers hf
  exact effective_of_margin_covers h hc hE hU hV mE mU mV

end
end SharpLN
