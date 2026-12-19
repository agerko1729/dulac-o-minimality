# Converse inclusion of the period reduct

`SharpPeriods.Converse.verified : Claims` identifies the first-order
sets definable with real parameters by naming all semialgebraic integral
templates with those definable by naming the regularized simplex
moments of `Primitive`. Any expansion naming these moments also defines
the transported graphs of `Cycles.Geometric` and
`Triangulating.Embedded` periods.

## Reduction

- `Primitive` uses the regularization `x / sqrt(δ²+x²)`, for `δ > 0`.
  An auxiliary factor tends to one in the interior of the simplex.
- `Signs` expresses arbitrary Boolean conditions as polynomials in
  limiting signs. This works when a test vanishes identically on a
  fiber. Dominated convergence recovers the exact volume.
- `Logic` and `Integrals` pass to arbitrary bounded regions by affine
  substitution, then to improper volumes, signed integrals and the
  locus of absolute convergence. The integral theorem permits zero
  integration variables and quantified input.
- `Branches` gives partial graph extensions for simplex moments and
  finite complex linear combinations. The slot set on which the
  extension agrees need not itself be definable. Assembly uses path
  components inside a finite cylindrical decomposition.
- `Reduct` passes from named graphs to first-order definable sets. It
  also permits transferring a sharp filtration to a language of the
  same strength whose atoms already have the specified costs.
- `Equivalent` proves that the moment kernels are semialgebraic and
  integrable. `Language` includes coefficient substitutions and
  recovers unsubstituted integral graphs by diagonal substitution.

The language comparison is qualitative. The numeric labels of
`Moments` serve only to select the named relations. The cost of a
period presentation and the realization of these moments by algebraic
cycles are separate results.
