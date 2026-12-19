# Absolute and relative periods in local coordinates

[`SharpPeriods.Intrinsic.branches_verified`](Branches.lean) gives the
unquantified graph and polynomial zero bounds with the manuscript’s
$K(N)$. [`input_verified`](Input.lean) also admits quantified cuts
and the smaller bound $L_0^{\circ 542}(2^{20}+N)$.
[PeriodRealized](../PeriodRealized.lean) places these and the
[finite diagram bounds](../PeriodDiagramAtlas.lean) in one filtration.

* [Syntax.lean](Syntax.lean) permits separate polynomial graph
  descriptions or quotients for the coordinate map and form
  coefficients. [Evaluation.lean](Evaluation.lean) identifies the
  resulting form on a test frame with the indexed sum of wedges.
* The [data on a fiber](Family.lean) use relatively open charts
  with local smooth extensions, agreement along analytic germs and
  the absolute or relative differential identities. At degree zero
  the restriction to the boundary must vanish. These conditions and
  closedness of the boundary are needed only at the slots used.
* [Represent.lean](Represent.lean) glues ambient forms by a partition
  of unity. [Independence.lean](Independence.lean) proves that every
  such representative gives the same functional on ordinary singular
  homology with complex coefficients.
* The partition of unity is never charged as a semialgebraic map.
  [Selection.lean](Selection.lean) chooses an active chart.
  [Pullback.lean](Pullback.lean) and [Density.lean](Density.lean)
  recover the simplex integrand from that chart almost everywhere.
  [Comparison.lean](Comparison.lean) gives bounded tables of
  integrals over a simultaneous triangulation of the pair.
* [Local.lean](Local.lean) assembles the graph using either a flat
  class or path-independent evaluation after transport. Constants
  may be chosen separately across the branch cuts. The bound is
  independent of the transported class.
