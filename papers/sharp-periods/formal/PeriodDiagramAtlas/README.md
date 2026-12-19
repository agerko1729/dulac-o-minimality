# Charted finite de Rham diagrams

Import `PeriodDiagramAtlas`. The graph theorems are in
`SharpPeriods.Diagram.Charted`.

## Theorems

* `periods` gives `Diagram.Conclusion Presented Boxes.periodFormat`.
  `periods_small` uses `Counts.upper 630`. Both use the proved
  integral estimate `Witness.integrals_verified`.
* `Presented.price_format` and `Presented.price` give the direct
  analytic graph estimates for one period. `Presented.definable`
  and `included` put these graphs in any reduct containing the
  semialgebraic integral language.
* `Given.price` replaces the tree hypotheses by sign budgets at
  depth j and gives depth j + 625.
* `Admits.cost` and `Admits.definable` work directly with a supplied
  pairing. It suffices that an `Input` computes the pairing at the
  slots reached by the graph domain.

## Hypotheses

A `Diagram.Shape` gives finitely many nodes arranged in columns.
Each arrow lowers the column by one. A `Scheme` gives the node
loci and arrow graphs in real coordinates. Its `valid_grouped`
theorem characterizes admissibility by continuous maps with exactly
those graphs and formal cancellation of their two-step composites.
`Diagram.Grouped.rational` accepts groups of equal composites with
vanishing sums of rational coefficients. The estimates allow complex
constant weights. They do not need a bound on the heights of those
constants or on columns beyond the relevant degrees.

`Sections` gives the used slots, a homogeneous chart cocycle on
each such slot and a proof of admissibility there. No formula for
the set of used slots is required. `Sections.existence` and
`Sections.evaluates` characterize the resulting pairing by the
integrals over tame representatives. `Diagram.Branch.continued`
expresses scalar continuation along paths in a branch. See
[the embedded diagram theorem](../PeriodDiagram/README.md) for
the transport and degree conventions.

`Sections.Syntax` bounds the degree, numbers of nodes and arrows,
real dimensions and the sign trees of the loci. Arrow graphs can be
given directly or by a finite list of charts with sign trees or
rational formulas. Local forms are given by
`Intrinsic.Atlas.Syntax`. These descriptions include separate
coordinate and coefficient graphs. The scalar continuation,
coefficient relation and cuts are separate from this template.
For a singular pair the identification of the supplied diagram
pairing with the desired period and its transport still belongs
to the presentation.

## Proof

1. `Feasible` tests coverage, functionality, the prescribed target
   and fiberwise continuity. `Validity` refines the slots by the
   coincidence patterns of the composites and tests cancellation.
2. `Scalars` realizes each local cocycle using the smooth gluing in
   `PeriodIntrinsic`. It turns every simplex in a moving cycle into
   a scalar integral description. Neither the smooth extensions nor
   the partition of unity have to be semialgebraic.
3. `AtlasInput` compares the resulting sum with the chosen branch
   along a path, using equality of the transported classes only at
   its endpoints. It keeps the branch degree separate.
4. `Template` derives each sign budget from the supplied syntax.
   The umbrella theorem combines these bounds with the volume
   theorem. The proof uses 5 iterations for syntax, 44 for arrow
   validity, 289 for reduction, motion and the chart integrands,
   40 for summation and 252 for integration.