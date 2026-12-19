# Frobenius and rationality

`SharpPeriods.Split.verified` contains both specialization theorems
for a finitely generated subring of an arbitrary characteristic-zero
field.

- `specialize` preserves a specified nonzero element in some field
  specialization at each sufficiently large prime. `specialize_large`
  allows any prescribed lower bound on the prime.
- `rational` gives a rational value for any element fixed by every
  residual Frobenius at all sufficiently large primes.

## Proof

`Specialize` uses Chevalley's theorem. The image of the complement of
the zero locus contains the generic point, hence a principal open.
`Field` shows that the residual condition survives field operations
and transport in either direction through an embedding. A
transcendental value could survive specialization as a polynomial
variable, which cannot be fixed by Frobenius.

`Twin` specializes two complex embeddings simultaneously, preserving
a chosen nonzero difference. On each image of the ring of integers
a finite set of generators has values in the prime field. The two
kernels are therefore distinct prime ideals of norm `p`.

`Rational` rules out these two ideals at every large prime.
Use one choice over each prime to represent the norms
`N! * k + 1`, avoiding every ideal of the other choice. Multiply
each such ideal by the second choice over a prime `p`. These ideals
distinguish both `p` and `k`. The number field asymptotic for
ideals of bounded norm would bound the sum of the prime reciprocals.
Their divergence forces the simple number field to have degree one.

The proof is qualitative. It gives no numerical denominator bound
for the resulting rational value.
