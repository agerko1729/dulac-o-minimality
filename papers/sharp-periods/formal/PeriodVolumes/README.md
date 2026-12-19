# Semialgebraic integrals

Import `PeriodVolumes`. The declarations in this directory belong to
`SharpPeriods.Volumes`.

## Reduction to a single weighted family

`volume_reduction_verified : ReductionClaims` gives a primitive-recursive
cost for the absolute convergence locus and the graph of the actual Mathlib
Lebesgue integral there, given a primitive-recursive cost for the weighted
families. `WeightedEstimate.quantified` gives the separate bounds for format
and degree. It takes one weighted estimate and a real sign formula for the
partial graph of the integrand. Quantifiers may alternate, and the formula
may be arbitrarily long for a fixed list of tests.

The weighted family has labels $P_0,\ldots,P_\ell,Q$ in independent copies
of the same full coefficient space. On the closed ball of radius two,
$Q>\prod_i P_i$, and on its boundary $P_0<0$. The integral is over the open
ball where every lower label is positive. Its integrand is
$\sqrt{\prod_iP_i/Q}$. The required estimate concerns this graph on the
admissible part of **any one dense set** of coefficients. In particular,
`generic_dense` allows the complement of a nonzero polynomial's zero set.
`region_budget` gives the sign bound after imposing admissibility.

The reduction follows §§4.3–4.4 with two changes. The ball label varies
along with the others. At the limit it is $1-\sum_j x_j^2$. Lower labels
approach their targets strictly from below on the closed ball. This gives
pointwise convergence even at parameters where a polynomial is identically
zero. The Boolean decomposition treats equality by subtraction and handles
the same exceptional parameters. Neither step discards a parameter set of
measure zero.

- `Subgraphs`, `Measure`, `Improper`, `Signed` prove the signed subgraph
  identity and the criterion for absolute convergence by exhaustion.
- `Boolean`, `Signs`, `Strict`, `Parts`, `Reduction` pass from a quantified
  input formula to bounded strict sign regions.
- `Weighted`, `Arrangement`, `Coordinates`, `Generic`, `Region`, `Limits`,
  `Approach`, `Substitute`, `Universal` prove convergence in coefficient
  space and bound the cost of specialization.
- `Rates` gives the uniform primitive-recursive transformation.

The cost of the weighted graph itself is the remaining premise of
`ReductionClaims`. The [flat equations](../../../../docs/SharpPeriods.md#flat-equations-for-weighted-volumes)
give a finite-dimensional horizontal system on a dense open set.
A global bound from the original input remains open in arbitrary dimension.

## Polynomial integrals on the real line

`Line.polynomial_integrals_verified : Line.Claims` is unconditional.
It gives one effective sharp filtration for all the specified graphs,
the absolute convergence loci and polynomial zero bounds.
`Line.input` constructs the data from a quantified formula and a
polynomial of any degree. A user with a sharper geometric bound on the
number of fiber components can supply it in `Line.Input`.

For $k$ parameters, at most $M$ components per fiber, a sign formula
using $N$ coordinates, test budget $H$ and polynomial degree $d$, the
sharp format is $\max(2k+2M+5,N)$ and the degree is $\max(1,H,d)$.
The automatic bound on $M$ depends only on $N,H$. In particular, increasing
the degree of the integrand does not change the format. The intermediate
`Line.polynomial_cost` works for any family with a bound in the analytic
filtration and a uniform component count.

`Tiling` describes a bounded fiber up to its finitely many endpoints.
`Primitive` integrates a multivariate polynomial in its last variable.
`Tails` proves that on unbounded fibers the only integrable polynomial
is the zero polynomial in that variable. `LineCosts`, `Line` and
`LineTheorem` quantify over endpoints and retain the original degree
charges in the sharp filtration.
