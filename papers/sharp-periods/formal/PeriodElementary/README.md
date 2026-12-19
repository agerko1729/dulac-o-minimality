# Triangulation at fixed dimension

Import `PeriodElementary` for
`SharpPeriods.Elementary.verified : Claims`. The triangulation estimate
is unconditional. The last clause for period graphs takes a numerical
integration bound as a premise.

## Uniform Hardt triviality

For parameter dimension plus fiber dimension at most `n`, and number
and degrees of tests and number of labels at most `d`, the full cost
is bounded by a polynomial in `d`. Its coefficients and exponent depend
only on `n`. This includes the number of parameter pieces, the number
of vertices, and the graph of the realization. The product respects the
relative boundary and every extra label. In fiber dimension `m`, each
point is supported on at most `m+1` vertices.

- `Heights` and `Sheets` use the signs of all derivatives at three
  heights simultaneously. These signs, the endpoint tests and the
  minimizer relations suffice to recognize each ordered height. This
  keeps the number of eliminated variables independent of the degree.
- `Power` charges only realized sign patterns when projecting. The
  same argument bounds the active sublists needed over the parameters.
- `Sparse` counts vertices in a prism and removes all unused vertices.
  A chain of faces has distinct cardinalities. In a staircase simplex,
  at most one base vertex occurs at two different heights.
- `Induction` tests the interpolation separately on consecutive pairs
  of levels. `Realize` uses affine coordinates on each small support.
- `Hardt` gives `hardt_poly`, the polynomial estimate, and `hardt`,
  an estimate in the period hierarchy. At input bound `s ≥ n, d`,
  the full polynomial cost is at most `Counts.upper 10 s`. If
  `s ≥ Counts.upper 12 n` and `s ≥ d`, one application of
  `levelZero` to `s` suffices.

## Period graphs

`models`, `slot_models` and `guarded_models` use `Counts.upper 200 N`.
The last two require relative closedness only at the selected slot.
`Periods` proves the sharp conclusion for `Triangulating.Embedded` at
`Counts.upper 498` and at the stated `periodFormat`, assuming
`Volumes.IntegralBound (Counts.upper 252)`. The numerical calculation
includes subdivision, the coefficient and simplex tests, and integration.
It preserves the varying degree of the cut domain.
