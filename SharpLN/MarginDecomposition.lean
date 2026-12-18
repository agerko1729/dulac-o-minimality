module

public import SharpLN.ArityDecomposition
public import SharpLN.MarginCriterion
import all SharpLN.MarginCriterion

@[expose] public section

/-!
# Two geometric inputs for the sharp LN exponential theorem (§§7–9)

On uncompressed coordinates the regularity tests, selection
of individual wall graphs, and common refinements preserve
the sharp cost estimates. Thus the nondefinable compact
cover hypothesis of §8 suffices for sharp definable cell
decomposition. The two hypotheses below still require
independent geometric estimates.
-/

namespace SharpLN.Presentation

open LN Filtration

set_option autoImplicit false

variable {E U V : ℕ → ℕ}

/-- The effective filtration and sharp cylindrical cells follow
from independent products on polynomial supports and compatible
preconnected covers of compact projection limits. -/
theorem effective_of_margin_covers (src : SourceEstimate MarginBlocks E)
    (cov : CoverBounds (sources MarginBlocks) compress U V)
    (pe : Primrec E) (pu : Primrec U) (pv : Primrec V)
    (he : Monotone E) (hu : Monotone U) (hv : Monotone V) : EffectiveLNExp := by
  have ha := marginFormat_mono hu
  have hb := marginExponent_mono he hv
  have hc := definableTable_local src (margin_covers cov hu hv) (margin_tables src cov)
    MarginBlocks.exp he ha hb
  exact Arity.effective hc cov (coverFormat_primrec (marginFormat_primrec pu))
    (coverExponent_primrec pe (marginExponent_primrec pe pv)) pu pv
    (coverFormat_mono ha) (coverExponent_mono he hb) hu hv

end SharpLN.Presentation
