# Quantitative period bounds

The bound `SharpPeriods.Counts.upper k N` is
`levelZero^[k] (2^20 + N)`. Import `PeriodCounts` for the closed
specification `SharpPeriods.Counts.verified : Claims`.

- `Scales` bounds the raw packing cost, selector, coefficient norms,
  sector presentations, both costs of the horizontal family, and
  the sign tests for the admissible volume domain.
- `Integral` bounds graphs of the weighted volume and parameter
  integrals, including the locus of absolute convergence. If the
  numerical lift and the fixed dimensions and degrees fit in
  `upper k N`, the volume on the dense locus costs at most
  `upper (k+104) N`, the full admissible locus costs at most
  `upper (k+106) N`, and semialgebraic integration costs at most
  `upper (k+133) N`.
- `Configuration` proves the existence of the algebraic labels
  and local models with the required differential laws and a
  uniform discrete size bound of `upper 100 N`. The height
  estimate on the ordinary system uses 17 iterations, the
  projective alteration 53 and the logarithmic model 30.

`ScaleBound k` expresses the remaining conversion from the
existence of some common analytic estimate to a numerical
bound on that estimate. The conversion may choose a new list
of labels. This module states that premise explicitly in
`scale_integral` and `scale_period`.
