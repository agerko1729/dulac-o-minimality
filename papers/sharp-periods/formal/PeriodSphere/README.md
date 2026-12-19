# Smooth affine periods and semialgebraic integrals

Import `PeriodSphere`. The principal result is `SharpPeriods.Sphere.verified`.

## Which periods suffice?

Take arbitrary complex polynomials $D_j(s,y)$ and $H(s,y,z)$.
Use the affine family

$$
\sum_{i=0}^n y_i^2=1, \qquad z_j^2 D_j(s,y)=1
$$

and its regular relative form
$H\,d(y_1^2)\wedge\cdots\wedge d(y_n^2)$.
Restrict the parameters to the open complex set where each
$D_j$ has strictly positive real part everywhere on the real sphere.
On the real sphere take the unique lifts with $\Re z_j>0$.

`period_language` proves that an expansion of the real field
defines all these complex scalar period graphs if and only if it
defines the absolute convergence loci and partial integral graphs of
all semialgebraic real-valued families. The comparison uses real
parameters. `quantified` permits a quantified sign formula for the
integrand graph. `same_sets`, `same_embedded`, `same_differential`
and `geometric_language` compare the resulting structure with the
integral templates and the period structures specified in the other
trees. No estimate on zeros or hypothesis on the cost of a period
enters these comparisons.

## Algebra, cycles and integration

* `Equations` through `Points` construct the coordinate ring,
  prove `Algebra.Smooth` over the parameter polynomial ring, and
  prove `Algebra.Etale` and `Module.Finite` over the principal open
  subset of the relative quadric. `System.complex_points` identifies
  ring maps over a prescribed complex parameter with the solutions
  above. `System.eval_asElement` evaluates polynomial regular
  functions at these points. `System.fiber_count` gives exactly
  $2^q$ sheets for $q$ nonvanishing denominators.
* `Chart`, `Cycle` and `Lift` construct the signed sum of the
  $2^{n+1}$ orthant maps from the standard simplex. Each face
  cancels with its reflection. `integer_weights` supplies the signs
  as integers. `Lift.transport` uses the induced map of ordinary
  singular homology over the path, and `System.travels_iff` gives
  uniqueness on product strata supplied by `System.subdivision`.
* `Exterior` and `Level` prove that on a regular complex level set
  a holomorphic coordinate wedge of top degree is closed under
  Mathlib's real exterior derivative. `Rank` computes the vertical
  complex Jacobian and the unique tangent lift.
* `System.unique_pairing` descends integration to ordinary
  singular homology with complex coefficients by semialgebraic
  Stokes. `System.period_eq` computes that pairing by Bochner
  integrals over the standard simplex. `System.period_holomorphic`
  differentiates under these integrals.
* `Regularized.evaluates` constructs a polynomial system for each
  regularized sign moment in `PeriodConverse`. Every orthant
  contributes the same amount after multiplication by its
  orientation sign. The weight divides by the number of orthants.

The first-order equivalence does not supply a numerical bound for
the complexity of the inverse reduction. `same_filtration` transfers
a given sharp filtration of the differential periods to the sphere
expansion with identical costs.
