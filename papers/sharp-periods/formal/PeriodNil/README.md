# Arithmetic nilpotence of the period equations

`SharpPeriods.Nil.verified` collects two consequences of the polynomial
`GKZ.Laws D s`. In `PeriodNil.GKZ`, `of_gkz` gives a
`Horizontal.Principal.NilModel` of the complexified real system.
`uniform_of_gkz` proves more. There is one finitely generated differential
subring of the rational function field containing every coordinate and
matrix entry. Each coordinate has one exponent `k` such that for every
odd prime `p`, the iterated covariant derivative of order `p*k` on
every standard row belongs entrywise to `p` times the subring.

## Proof

- `Joint` proves that the homogeneous Euler and box equations have
  only the zero solution over any field extension in which the
  coefficient variables are algebraically independent. A nonzero
  solution gives a nonzero vertex of the degree simplex. Normalize
  this slot to one. The exchanges recover all entries from vertex
  slots and immediate neighbors. The Euler equations recover the
  corresponding coefficient variables from the other coefficients
  and the normalized solution. This contradicts independence because
  the vertex slot no longer needs a generator.
- `Symbol` uses the fraction fields of prime quotients to put each
  variable in the radical of the characteristic ideal. A finite set
  of coefficients suffices to specialize the power identities into
  any commutative ring.
- `Weyl` proves the falling factorial identity
  `(X*T)^p - X*T = X^p*T^p` when `T*X = X*T + 1` and `p = 0`.
  `Annihilator` applies the symbol identities to commuting derivative
  powers and Frobenius multipliers, modulo the annihilator of a
  single row. `Reduction` works on the additive quotient by multiples
  of the prime.
- `Model` places a finite set of rational functions in a finitely
  generated differential subring. `Frame` restricts the covariant
  operators to its rows. `GKZ` transports denominator-cleared real
  polynomial identities into the complex function field.

The set of coefficients for the power identities and the exponents
are existential. This argument gives no numerical bound for their
size. It handles coordinate derivatives. Transfer to marked chart
directions and regularity at the divisor are separate tasks.
