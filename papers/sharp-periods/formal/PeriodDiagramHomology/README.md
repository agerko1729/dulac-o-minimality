# Rational diagram homology

Import `PeriodDiagramHomology`. The declarations are in
`SharpPeriods.Diagram`.

`homology_verified` gives the comparison with the rational
semialgebraic chains in the appendix. A `Geometry` with rational
weights has this comparison on every valid fiber in every
homological degree.

* `System.Supported.qChains` consists of the homogeneous chains
  supported on the specified simplices with rational coefficients.
  The coefficients use their images in the complex numbers.
  `qBoundaries` takes the differential of these rational chains
  in degree one higher. `QBetti` is the rational quotient of
  cycles by boundaries.
* `Geometry.complexify` gives a complex linear equivalence from
  the complexification of this homology to ordinary complex
  homology. The tensor product has the scalar factor on the left.
  `conversion` maps to the cycle classes used by the graph theorem.
  `tensor_pairing` computes the induced linear functional on pure
  tensors.
* `System.Morphism.natural` proves compatibility with maps of
  diagrams. `Geometry.agrees_iff` compares transport by the two
  endpoint inclusions when the arrows cancel formally on the path.
  The forward implication `travels` also works without this extra
  hypothesis. `Pairing.from_tensor` and `Pairing.tensor_iff`
  apply the comparison to scalar continuation.

The proof expands the coefficients of each finite chain in a
rational basis of the complex numbers. Rational coordinate
projections commute with the total differential. A projection
fixing 1 converts any tame filling of a rational boundary to a
rational filling on the same support. This gives injectivity.
Surjectivity uses the supported representatives from
[the finite diagram theorem](../PeriodDiagram/README.md).
No choice of basis enters the formula for the comparison map.