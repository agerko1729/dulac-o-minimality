# Periods of finite diagrams

Import `PeriodDiagram`. The declarations in this tree belong to
`SharpPeriods.Diagram`.

## Results

`verified` collects the graph, comparison and inclusion theorems.

* `periods` proves `Conclusion Embedded Boxes.periodFormat` given
  `Volumes.IntegralBound (Counts.upper 252)`. The conclusion gives a
  single effectively sharp filtration, the stated analytic graph bound
  and the original degree in the sharp filtration. `periods_small`
  uses 538 iterations of the paper's level-zero function.
* `Embedded.cost` has a variable volume bound. A bound of
  `Counts.upper j` gives the analytic format `Counts.upper (286+j)`.
* `Geometry.pairing` constructs the unique integral pairing of a
  fiberwise cocycle, and `Geometry.linear` proves linearity on
  cycles. `Forms.Differential.cocycle` tests the equation on tangent
  vectors using local extensions of the arrows. `Geometry.deRham`
  and `Geometry.embedded` supply a pairing and an input for the graph
  theorem.
* `included` puts the diagram language in any reduct containing the
  semialgebraic integral language, independently of the volume bound.

The geometric format in this tree bounds the ambient dimensions,
number of nodes, simplex degree, arrow multiplicities and polynomial
sign budgets for the node loci, arrow graphs, valid slots and form
coefficients. The input permits arbitrary complex constant weights
and uses ordinary singular chains with complex coefficients.
The coefficient relation and branch cuts have a separate degree.
`Pairing.flat_continuation` applies to flat sections.
`Pairing.Initial.continuation` permits monodromy of the class
when the scalar continuation is single-valued.

## Proof

1. `Total`, `Normalize` and `Image` define the graded differential,
   verify its square using formal cancellation of two-step composites,
   and correct chains one column at a time. Corrections of fillers
   establish injectivity on homology.
2. `PrismSeed`, `PrismCount` and `Rates` construct a natural affine
   prism, count its terms and prove the two column recursions.
   `Composition` and `Specialize` apply the homotopies to a single
   chain in the product indexed by the parameters. Its coefficients
   are fixed before specialization. The node homotopies need not
   intertwine the arrows.
3. `Trace`, `Input`, `Charge` and `Motion` bound the sign tests for
   the joint simplex maps. `Descend`, `Forms` and `Tangent` derive
   invariance of the integral by Stokes and the cocycle equations.
   In total degree k the column k+1 contributes an equation on
   vertices even though it contributes no form.
4. `Joint` proves joint continuity from a compact model of the
   compressed graph. `Partition`, `Slots` and `Cover` refine the
   Hardt products and the composite equality tests into open faces
   with controlled contractions.
5. `Represent` and `Periods` use finite core representatives and
   the bounded fillings in `PeriodFilling`. The exponent for a
   filling depends on the dimension. This lets all columns share
   one elementary bound. `Expansion`, `Branch` and `Template`
   sum the resulting simplex moments and price the cut domain.

The proof constructs a representative of each initial class at the
chosen starting point. It does not need a table of basis cycles at an
algebraic sample. It makes no assertion that a resolution diagram for
a singular variety can be found from its defining equations at the
same cost.
