# Effective semialgebraic triangulation

Import `PeriodTriangulation`. Names below belong to
`SharpPeriods.Triangulating`. The construction works over the
real numbers with arbitrary real coefficients.

## Main results

* `hardt_verified : HardtClaims` proves simultaneous Hardt
  triviality and triangulation for families in an embedded
  ambient space. It takes sign descriptions for the locus,
  the relative locus and any finite list of additional
  subsets. It returns a finite semialgebraic partition of
  the parameter space, an actual homeomorphism of the
  family over each piece with a product, unions of open
  faces for every label, and a uniform sign description of
  the realization graph. Empty and unbounded fibers are
  allowed. No trivialization or triangulation is an input.
* `triangulations_verified : PairClaims` produces the
  compatible pair and semialgebraic realization used in
  `PeriodCycles`. It allows a semialgebraic validity
  guard on the slots. Relative closedness is required only
  on that guard. Both directions of the products are
  jointly continuous.
* `periods_verified : Claims` reduces the sharp cost of
  a transported scalar period on such an embedded pair
  to the weighted integral estimate of `PeriodVolumes`.
  It constructs its own subdivision and finite simplicial
  model. The input still includes a relative homology
  pairing agreeing with integration on semialgebraic
  representatives, continuous semialgebraic coefficients
  on the relevant loci, and scalar continuation. It
  permits coefficients of the initial homology class of
  arbitrary size and monodromy of that class.

## Bounds and partition

Write `height N j` for `j` iterations of
`levelZero t = 2^((t+1)^4)` starting at `2^20 + N`.
If the sum of slot and ambient dimensions, the number of
extra labels and each sign budget are at most `N`, the
Hardt theorem gives the following bounds.

| Quantity | Bound |
| --- | --- |
| Size of the slot test list and vertex count | `height N (55*m+10)` |
| Number of answer vectors | `height N (55*m+11)` |
| Realization graph test budget | `height N (55*m+18)` |
| Uniform guarded pair cost `geometry N` | `height N (55*N+19)` |

Here `m` is the ambient fiber dimension. The charge bounds
both the number of polynomial tests and their degree. A
fixed answer vector to the slot tests defines a piece.
Pieces may be disconnected. The graph theorem subsequently
uses the connected cylindrical cells in `PeriodDomains`.
A subdivision obtained by any further restriction of a
piece retains the same charts.

`geometry_cap` proves `geometry N ≤ periodFormat (55*N)`.
The period cost from a weighted rate `W` is explicitly
`chainCost (integralPrice W) ∘ faceSize ∘ geometry`.
It is monotone and primitive recursive when `W` is.
The theorem keeps the original degree of the cut in the
sharp filtration. This calculation does not establish the
paper's literal bound `periodFormat N` for the complete
period construction.

## How the construction works

1. Drop the labels vanishing identically on the current
   fiber, then take the product of the remaining labels.
   For each possible degree and direction there is a
   semialgebraic validity guard. The leading homogeneous
   part and Schwartz–Zippel guarantee success on a
   finite grid, including nongeneric parameter values.
2. On a tilted cylinder, start at a nowhere-zero
   derivative. Between consecutive heights of the
   preceding derivative, minimize the absolute value
   of the next polynomial. Rolle's theorem implies
   injectivity there. The minimizer is unique and
   continuous even if the interval collapses. The
   resulting heights contain every real root in the
   interval. Quantify the entire triangular array in
   one block to avoid a degree-dependent elimination
   depth.
3. Pass ties and signs at the heights and midpoints
   to the induction in one fewer fiber dimension.
   On a barycentric subdivision, affine interpolation
   of heights at the barycenters preserves all ties.
   Continuity propagates a tie to smaller faces, and
   the largest face in a flag detects strict inequalities.
4. Identify coincident vertices of each prism. The
   staircase subdivision is bijective over the base
   and height. Moving the barycentric mass one row
   at a time proves surjectivity. The order prevents
   opposite changes in distinct rows, giving injectivity.
   Transfer the linear bands to the actual heights.
5. Use the compact complex to obtain joint continuity
   of the inverse. Compression into an open cube and
   selection by support then give the unbounded
   semialgebraic family with all its distinguished subsets.

The bounds concern existence and size of real descriptions.
The construction uses classical choice. It does not compute
algebraic coefficients or a sample point from a bit string.
