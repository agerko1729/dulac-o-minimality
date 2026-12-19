# Alterations with elementary size bounds

`SharpPeriods.Alteration.Gaps.verified` in `PeriodGaps` gives both
affine and projective normal-crossing charts for an arbitrary nonzero
complex polynomial. If `32 ≤ s` and the dimension and degree are at
most `s`, the affine bound is `levelZero^[50] s` and the projective
bound is `levelZero^[53] s`. These estimates include the number of
charts, ambient dimensions, monomial orders, and the degrees and
coefficient one-norms of the implicit equations and coordinate maps.
The affine charts lift all compact sets. The projective atlas has
compact lifting sets whose good points cover the entire principal open.

## Why the height is fixed

The first construction in `PeriodAlteration` projects tests on all
subclusters. Its degree estimate after a projection is exponential
in the previous degree. Here one polynomial of degree `d^2` in an
auxiliary variable annihilates all differences of two roots of a
degree-`d` monic polynomial. All coefficient comparisons on the base
together have degree polynomial in `d` and the input degree.

- `Projection` constructs this equation, records its nonzero
  coefficients and compares weighted coefficient ratios.
- `Comparison` finds two terms of comparable size in the equation.
  After a common ramification, each nonzero difference of bounded roots
  is comparable to a monomial in a finite totally ordered family.
- `Dominant` selects the least exponent occurring arbitrarily close to
  the center. Bounds away from the coordinate hyperplanes suffice to
  divide a regular function by its monomial there and across the axes.
- `Center` uses the diameter of the unordered roots to bound the
  centered coefficients. At least one coefficient remains nonzero at
  the center after scaling, because some gap has the stated lower bound.
- `Branches` splits the resulting coprime factors recursively. A
  single initial ramification suffices. No separability hypothesis is
  required, and coincident roots are retained.
- `Atlas` applies the existing blow-ups, finite arithmetic templates
  and compact lifting to this construction. `Cost` bounds iterations
  of polynomial growth before comparing them with the hierarchy.

The charts have complex coefficients. This construction bounds their
sizes and proves their existence. It does not compute the coefficients
or rationalize them.
