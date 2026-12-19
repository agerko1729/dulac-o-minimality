# Smooth projective periods

Import `PeriodCyclic`. The closed target
`SharpPeriods.Cyclic.verified : Claims` combines a geometric certificate
for each generator with the first-order language comparison.
`same_sets` identifies the definable sets of `Generated K` with those
of `Templates.Integrals H`, for all price functions. In particular the
conclusion includes absolute convergence loci and arbitrary restrictions
admitted by the integral templates. The comparison uses real parameters.
`complex_verified : ComplexClaims` gives the same result with both
real coordinates of the complex periods.

## Generators

Let `A` and `B` be homogeneous polynomials of degrees
`M = 2d + 3(n+1)` and `d`, with polynomial dependence on the slots.
The complex projective hypersurface has equation
`Z^(2M) = A(Y₀², …, Yₙ²)`. The base is the principal open on which
the determinant in `Fermat` is nonzero. The period uses real slots
where `A` is positive on the standard barycentric simplex.

- `Algebraic` proves properness over compact sets, the fiberwise
  Jacobian criterion in every chart, and regularity of the relative
  differential form by explicit polynomial quotients. `Projective`
  realizes points by Hermitian projectors and proves equality precisely
  up to a nonzero scalar.
- `Residue` proves invariance under changing the homogeneous lift
  and under adding radial components to tangent vectors. The form on
  a lift is `2^n B(Y²) ∏ Yᵢ² det[Y, dY] / Z^M`. Euler's identity
  gives its regular extension, including at `Z = 0`.
- `Form`, `Closed` and `Description` give a smooth, semialgebraic
  ambient representative. Its restriction agrees with the algebraic
  form. Its exterior derivative vanishes on fiber germs.
- `Sphere`, `Integral` and `Pairing` lift the signed sphere cycle
  through the positive root. They prove transport along every path in
  the parameter domain and compute the period in absolute singular
  homology. Its value is `2^(n+1)` times the simplex integral of
  `B(u) ∏ √uᵢ / √A(u)`.

## Converse

`Deform` perturbs a positive denominator toward a Fermat polynomial.
The determinant is nonzero on a punctured interval in each parameter
fiber and the integrals converge as the perturbation tends to zero.
`Language` recovers all regularized sign moments by homogenization
and polynomial arithmetic. `PeriodConverse` supplies the limit and
exhaustion arguments for general semialgebraic integrals.

`Generators` records these periods in `Stokes.Given`.
`period_language` and `between` give the comparison for arbitrary
expansions and intermediate period classes. The cost of a generator
is a finite witness for the semialgebraic presentation. No effective
cost in the reverse direction is asserted. The geometry uses equations,
Jacobian surjectivity and overlapping differential forms in projective
coordinates. It does not require a general scheme-theoretic theory
of smooth morphisms or a de Rham comparison axiom.
