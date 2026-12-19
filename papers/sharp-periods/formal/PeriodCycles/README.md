# Triangulated relative periods

This package connects §4.5 of the period paper with Mathlib's relative
singular homology of topological pairs over ℂ and Bochner integration.
Import `PeriodCycles`. Names below are in `SharpPeriods.Cycles`.

## Main results

| Checked proposition | Scope |
| --- | --- |
| `Chains.comparison_verified : Chains.ComparisonClaims` | Every relative singular class of a finite geometric simplicial pair has a simplicial representative. A simplicial chain vanishes in the quotient by relative singular boundaries exactly when it has a simplicial filling modulo the relative subcomplex. |
| `cycle_reduction_verified : ReductionClaims` | A comparison with finitely many semialgebraic simplex moments and a uniform weighted-integral estimate imply a sharp cost for all scalar continuations. |
| `triangulated_verified : TriangulatedClaims` | Constructs the finite comparison from a compatible triangulation and an integration pairing. In the cost, it suffices to count the original vertices, dimensions, and tests on the realization and form coefficients. The weighted estimate remains a hypothesis. |
| `Polynomial.polynomial_cycles_verified : Polynomial.Claims` | Unconditional estimate for a supplied comparison with polynomial dependence on the slots. The number of terms is unrestricted. |
| `Polynomial.triangulated_verified : Polynomial.TriangulatedClaims` | Unconditional estimate for a compatible triangulated integration pairing with polynomial dependence. There is no charge for the number of vertices or the semialgebraic complexity inside a simplex. |

The common `Conclusion` includes a primitive-recursive monotone format
`K`, an explicit cost in the original ambient filtration, a sharp
filtration retaining the degree of the cut formulas, and polynomial
bounds on the components of polynomial zero sets. For an unquantified
cut the charge in the sharp filtration is exactly `(K N, D)`.
With `r` auxiliary real variables, the format also dominates the
total number of cut variables. The scalar may be recorded through
one or two real-linear output coordinates.

## Geometry and analysis

* `analytic_ae` proves local analyticity almost everywhere on the
  source of a single-valued semialgebraic graph. `density_integrable`
  bounds each Jacobian minor by change of variables after a
  connected-fiber decomposition. It applies to continuous compact
  semialgebraic simplex maps with unbounded derivatives.
* `Chains.integrate` evaluates a Mathlib continuous alternating
  form on a singular simplex. It uses the independent barycentric
  coordinates and the actual Lebesgue integral of the pullback.
  `simplex_congr` proves independence of the extension off the
  simplex. `simplexIntegral_zero` gives ordinary evaluation in
  dimension zero.
* `Chains.encode_boundary` identifies the alternating face
  differential in free coordinates with Mathlib's differential.
  `Chains.finite_kernel` uses iterated barycentric subdivision,
  carrier-preserving vertex approximation and a simplicial
  correction homotopy. Degenerate and differently ordered
  vertex simplices are allowed.
* `Transport.Flags.coreMap_iso` applies to unions of relatively
  open faces when the relative part is closed in the total part.
  The retraction keeps the vertices of the barycentric subdivision
  corresponding to included faces, then renormalizes their weights.
* `Transport.Product.unique_transport` proves uniqueness of
  transport over a product with jointly continuous forward and
  inverse maps. `Pairing.flat_continuation` and
  `Pairing.Initial.continuation` allow flat sections and
  path-independent scalar continuation from an initial class.
  The latter does not require path-independent continuation of
  the class. `Comparison.constant_chain` extracts one vector of
  complex coefficients on each cut piece.
* `Chains.Stokes.descend` and `Triangulation.of_stokes` construct
  the unique fiber pairing from finite cochain identities.
  `Triangulation.Realization.evaluates_of_fiber` goes in the
  other direction. A given pairing agreeing with the integrals
  on semialgebraic singular representatives computes the
  triangulated moments.
* In the polynomial case, interpolation on the slot set gives
  degree at most `n*d+e` for an `n`-simplex whose map and
  evaluated form coefficients have respective degrees `d`
  and `e`. Neither a polynomial extension in the simplex
  variables nor a regularity bound on their derivatives is
  needed.

## Inputs for the general period theorem

| Input | Where it is used |
| --- | --- |
| A product of pairs on each slot piece, compatible open faces, and a semialgebraic realization | `Triangulation` and `Triangulation.Realization` specify the geometry. |
| An integration pairing on the relative groups | `Chains.Evaluates` states agreement with actual integrals on semialgebraic cycles. Finite Stokes identities suffice for constructing a pairing in one chart. Compatibility across charts still requires geometric identities or a given global pairing. |
| A flat section or path-independent scalar germ with lifts | `Pairing.Continuation` records the continuation used in assembly. |
| A uniform estimate for the strict weighted volume family | `Volumes.WeightedBound` enters the two general cost propositions. The polynomial results are independent of it. |
| An algebraic presentation of the pair, forms and their transport | The passage from abstract algebraic families and derived diagrams to the concrete topological and integration data is outside these propositions. |

The size of a representing singular chain, the winding of a path,
the coefficients of a homology class and the values of polynomial
coefficients do not enter the format or degree.
