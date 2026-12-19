# Semialgebraic Stokes and relative periods

Import `PeriodStokes` from the periods source root. Names below are in
`SharpPeriods.Stokes`.

| Theorem | Content |
| --- | --- |
| `stokes_verified` | Stokes on every continuous semialgebraic simplex for complex-valued forms that are $C^1$ near its image |
| `simplex_stokes` | The same identity for forms valued in a finite-dimensional real normed space |
| `face_stokes` | The oriented face sum for a Mathlib singular simplex |
| `homology_verified` | Tame representatives of every relative class, tame fillings of all tame null classes and the unique relative integration pairing |
| `periods_verified` | The sharp filtration, graph costs and polynomial zero estimates for transported periods of `Differential` data, conditional on a uniform weighted integral bound |

## Approximation of the integral

`Area` counts the pieces on which each projected simplex map has connected
fibers. The change of variables theorem bounds the integral of the absolute
Jacobian on these pieces. `Estimate` expands an alternating form into its
coordinate coefficients and minors.

`Secant` combines two maps $g,f$ as $x\mapsto(g(x),(f(x)-g(x))/\delta)$
when their uniform distance is at most $\delta$. This map has a fixed
compact target and a sign budget bounded by the sum of the two original
budgets. The two linear projections differ by a factor of $\delta$.
`integral_stable` compares the pulled back coefficients on the
common target. No bound for the derivatives of the original maps enters
the estimate.

`Body` through `Budget` construct Lasry–Lions regularizations coordinate
by coordinate. The minimizing and maximizing variables both range over
a fixed compact convex set. The quadratic penalties give a Lipschitz
derivative and uniform convergence. Eliminating the two blocks of
optimization variables gives one sign budget for every scale.

`Slice` through `Divergence` integrate partial derivatives by Fubini
and the fundamental theorem for absolutely continuous functions. The
orientation calculation uses the wedge with the sum of the coordinate
differentials. `Pullback` applies Mathlib's exterior derivative chain rule
at almost every point. `Limit` passes the identity to the continuous map
and all its faces, using stability. `Boundary` identifies the affine faces
with the face operators of Mathlib's standard simplex.

## Relative integration

`Tame` through `Polyhedron` show that the subdivision, rounding and
cone homotopies preserve semialgebraic singular chains. For a particular
chain, the union of the images of its finitely many simplices is compact
and semialgebraic. `Anchor` and `Select` use this set as an extra label
in a triangulation. It then lies entirely in the barycentric core, where
finite simplicial chains already compute ordinary relative homology.
`Homology` transfers the resulting filling to the original fiber.
The fiber may be unbounded and the boundary need only be relatively closed.

`ClosedPair` requires ambient $C^1$ forms locally at the relevant
points, closedness of the top form on the fiber, and equality to the
exterior derivative of the correction on the boundary. For degree zero
the relative restriction is zero. `Agrees` tests identities after pullback
by analytic germs in the locus. `Agrees.of_polynomials` gives a sufficient
criterion in terms of the common kernels of the differentials of defining
polynomials. `integration_pairing` proves existence and uniqueness
of a complex-linear functional equal to the top integral minus the
correction integral on the boundary of every tame relative cycle.

## Scope of the period conclusion

`Differential` includes a bound on the semialgebraic descriptions of the
family and its form coefficients. It constructs the pairing on each valid
fiber. `Given` uses this pairing and the scalar continuation condition
from `PeriodCycles`. The class may have monodromy. The format is
`Triangulating.format (integralPrice W)` for a monotone primitive-recursive
weighted integral profile $W$. The degree of the branch domain remains
unscaled in the sharp filtration.

The Stokes, comparison and pairing theorems are unconditional. The period
theorem still takes the weighted integral estimate and the finite embedded
coefficient and differential data. It does not derive these presentations
from arbitrary algebraic schemes or prove a general algebraic de Rham
comparison theorem.
