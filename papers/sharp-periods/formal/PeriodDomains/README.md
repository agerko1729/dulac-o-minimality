# Quantified domains and geometric period bounds

[Theorem 1.1](../../paper.tex#L100) has Lean proofs for transported
zero-form pairings and for the exact relative one-forms described
below. The general domain and degree argument is also available
for other periods once the costs of their basis evaluations are known.

## Geometric statements

The [entry module](../PeriodDomains.lean) imports two closed theorems.
All names in this guide are relative to `SharpPeriods`.

| Theorem | Input | Conclusion |
| --- | --- | --- |
| [`Boxes.zero_periods_verified`](ZeroTheorem.lean) | Semialgebraic graph of a fiber and a closed zero-form, coefficient relation, branch cuts, scalar period given by transported point sums | `Boxes.ZeroClaims` gives the analytic graph bound, a sharp filtration in the expansion by these graphs, sharp cell decomposition and polynomial bounds on the connected components of polynomial zero sets. |
| [`Relative.exact_periods_verified`](Relative.lean) | Exact one-form with a primitive, relative correction and a finite real chain of smooth arcs whose boundary class is transported | `Relative.ExactClaims` gives integrability and the same graph and zero bounds. One sharp filtration retains both types of period costs. |

Write $b$ for the number of real parameters, $a$ for the number of
slots, and $r$ for the maximum number of auxiliary real variables
used in a domain formula. For template size $N$ and sign budget $D$
the analytic graph costs are bounded by

$$
F_\Psi=K(N),\qquad
D_\Psi=(K(N)+3)(D+K(N)+2)^{1000^{b+a+r+2}}.
$$

The cost in the sharp filtration is $(\max(K(N),b+a+r),D)$.
At $r=0$ the format is $K(N)$. The effective exponent is monotone
and primitive recursive. The polynomial zero bound also holds in
parameter dimension greater than one.

### Zero-forms

[`ZeroPeriod`](ZeroTheorem.lean) includes the actual fiber and form.
The [syntax bound](Syntax.lean) counts the distinct tests in their
joint graph, the nodes of each polynomial tree, and the largest exponent.
It allows arbitrary real constants. The [integer estimate](Majorant.lean)
bounds the resulting format by four iterations of $L_0$ at $2^{20}+N$,
hence by the paper's $K(N)$.

The integral over a zero-cycle is the sum of the form values at its
points with their coefficients. [`PointCycles`](ZeroForms.lean) allows
an unbounded number of points, with arbitrary matrix coefficients
on real value coordinates. On any admissible path, continuous lifts
give the specified scalar at the endpoint. The points themselves
can have monodromy. [`ZeroPeriod.of_covering`](ZeroTheorem.lean)
derives this hypothesis for finite covering families from
[scalar independence from an initial cycle](PointTransport.lean).
Finite fibers need no differential condition.

For positive-dimensional fibers,
[`closed_zero_form`](Closed.lean) proves local constancy from vanishing
of the derivative within the fiber. A [slice of a cylindrical cell](Fibers.lean)
is connected, so each fiber has only finitely many form values.
Their [continuous sections](Sheets.lean) have disjoint graphs over
the slots being used. Continuous transport stays on one section.
[Collecting coefficients](Linear.lean) associated with the same section
gives a bound independent of the original chain length.

### Exact relative one-forms

[`OneChain.integral_exact`](ExactIntegral.lean) identifies
$\int_\gamma df-\int_{\partial\gamma}\eta$ with the zero-form
pairing of $f-\eta$ on the formal boundary. It uses Mathlib's
curve integral and proves integrability on each arc. The differential
of $\eta$ on the relative subspace $Z$ must agree with the restriction
of the one-form. By [`closed_relative_form`](Closed.lean), $f-\eta$
is locally constant there. Pairing is invariant under addition of
boundaries of continuous paths in $Z$.

[`ExactPeriod`](Relative.lean) charges the semialgebraic graph of
$(f-\eta)|_Z$ in the template. The primitive and this graph description
are supplied. Boundary transport allows changes of representative by
a boundary in $Z$. No degree bound on the paths and no upper bound on
the number of arcs are needed. The theorem gives no procedure to find
a primitive for a general one-form.

## Domain restrictions and transported classes

[Sign formulas](Formulas.lean) use the next auxiliary real coordinate
for each quantifier. All polynomials are renamed into one common
ambient list before [charging distinct tests](Signs.lean).
Quantifiers can alternate and formulas can have different depths.
[Quantifier elimination](Elimination.lean) produces actual syntax for
a quantifier-free formula, counting every test occurrence in it.

[`quantified_decomposition`](Decomposition.lean) constructs a common
cylindrical partition before the formulas are selected. The cell count
and the sum of the description costs, including repetitions across all
levels, satisfy the bound in [§5.1](../../paper.tex#L3087).
The [continuous root walls](Roots.lean) produce [recursive cells](Shapes.lean)
with local regular polynomial equations. [Vertical projection](Contraction.lean)
is a homotopy equivalence, so each cell is contractible.

[`quantified_assembly`](Assembly.lean) and [`branch_cost`](Branches.lean)
give the [§4.7](../../paper.tex#L2957) expression bound. Only cells at
level $b+a$ enter the expression, so the analytic format is independent
of $r$. [`transported_cost`](Transport.lean) uses composition of transport,
scalar independence from an initial class, and bounded tables of basis
evaluations with coordinates constant in each slot trivialization.
[The union and zero estimates](Consequences.lean) give the bounds for
several templates and intersections with polynomial hypersurfaces.

For arbitrary higher-degree periods, constructing these bounded tables
from the algebraic family and its de Rham data remains an additional
geometric problem. The zero-form and exact relative results above
require no hypotheses on expression costs.
