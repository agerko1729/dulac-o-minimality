# Algebraic periods in Lean

[Theorem 1.1 of the manuscript](../papers/sharp-periods/paper.tex#L100)
remains open for general algebraic periods. All names below are relative to
`SharpPeriods`. The [proof guide](../papers/sharp-periods/formal/README.md)
also covers the polydisc and Legendre languages and the lower bound on
cylindrical partitions.

## Which families have graph bounds?

* [`Boxes.zero_periods_verified`](../papers/sharp-periods/formal/PeriodDomains/ZeroTheorem.lean)
  covers closed zero-form pairings with transported point cycles.
  [`Relative.exact_periods_verified`](../papers/sharp-periods/formal/PeriodDomains/Relative.lean)
  covers exact relative one-forms on the specified arc chains, with a
  supplied primitive and a charged boundary graph. Both use the paper's
  $K(N)$ and retain the sign degree in a common sharp filtration. The
  cost is independent of the number of terms in the cycle.
* [`Volumes.Line.polynomial_integrals_verified`](../papers/sharp-periods/formal/PeriodVolumes/LineTheorem.lean)
  covers polynomial integrands on the line over quantified semialgebraic
  parameter families. It treats unbounded fibers and returns both the
  absolute convergence locus and the graph on that locus.
* [`Boxes.transported_cost`](../papers/sharp-periods/formal/PeriodDomains/Transport.lean)
  assembles general branch graphs from bounded tables of basis
  evaluations. The common cylindrical partition is constructed for
  arbitrary Boolean formulas and alternating quantifiers.
  [`Volumes.volume_reduction_verified`](../papers/sharp-periods/formal/PeriodVolumes/Rates.lean)
  obtains a primitive recursive estimate for semialgebraic integrals
  given a primitive recursive estimate for one family of weighted volumes.

## Flat equations for weighted volumes

[The reduction](../papers/sharp-periods/formal/PeriodVolumes/README.md)
uses polynomials $P_0,\ldots,P_\ell,Q$ of degree at most $d$ in $m$ real
variables. All coefficients vary independently. Require $P_0<0$ on the
sphere of radius two and $Q>\prod_i P_i$ on the closed ball. The value
is the Lebesgue integral of $\sqrt{\prod_i P_i/Q}$ in the ball where
all lower labels are strictly positive. A graph bound is needed only
on the admissible part of one dense set of coefficients. The reduction
recovers values at exceptional parameters, including identically zero
labels, by limits.

For $d>0$,
[`Flat.Volume.flat_volume`](../papers/sharp-periods/formal/PeriodFlat/Volume.lean)
constructs a nonzero real polynomial $H$, real polynomial matrices
$A_j$, a polynomial row $L$ and a vector $v$ obtained by retaining or
zeroing specified inverse square root moments. On the admissible part
of $H\ne 0$ the vector is differentiable and satisfies

$$
H\,\partial_j v=A_jv,\qquad H\,\mathrm{volume}=Lv.
$$

The curvature of $A_j/H$ vanishes identically after clearing
denominators. With $q=\ell+2$, the number of states is at most
$C=(1+k)^m$, where $k=(m+q)d$. The matrix entries and $H$ have
total degree at most

$$
B=4^C\big((2+qC)(1+2k)+1\big)(qC+1).
$$

Each entry of $L$ has degree at most $\ell+1+B$.

1. [`Transport.verified`](../papers/sharp-periods/formal/PeriodTransport.lean)
   proves integrability, differentiation and the vertical divergence
   identity for actual Lebesgue moments when polynomial lifts exist.
   A regularization estimate controls the derivatives at moving zeros.
2. [`Connection.exists_pivot`](../papers/sharp-periods/formal/PeriodConnection/Pivot.lean)
   supplies lifts on a dense open set. At a diagonal specialization,
   independent minors give spanning in bounded degree. Cramer's rule
   then gives polynomial numerators with one common denominator.
3. [`Connection.weighted_system`](../papers/sharp-periods/formal/PeriodConnection/Weighted.lean)
   uses the Euler field and the vertical relations to reduce all
   higher moments. It bounds the number of moments and the degrees in
   the coefficients and the reciprocal of the pivot determinant.
4. [`Flat.rational_reduction`](../papers/sharp-periods/formal/PeriodFlat/Theorem.lean)
   applies to **any** finite real rational linear differential system.
   Commuting mixed derivatives gives polynomial relations on every
   solution. A failure of the proposed recovery map to respect the
   differential equations gives further relations. Each nonzero
   relation eliminates a coordinate and increases the degree bound by
   at most a factor of four. The final equations have zero curvature
   and an exact rational map back to the original system.

## Equations over the integers

The stronger theorem
[`Height.bounded_volume`](../papers/sharp-periods/formal/PeriodHeight/Theorem.lean)
supplies the same certificate, including flatness and the integral
identity, with **integer** coefficients. Put $r$ equal to the number
of monomials of degree at most $k$ in $m$ variables. The common
denominator and equation entries have degree at most $4^r(1+2qr)$.
The output degree is at most $\ell+1+4^r(1+2qr)$.

For $m,d,\ell\le N$ and $d>0$, the number of parameters, the number
of states, the degrees and the absolute values of **all** the
integer coefficients are at most

$$
L_0^{\circ 17}(2^{20}+N)\le K(N),\qquad L_0(t)=2^{(t+1)^4}.
$$

The input parameter values may be arbitrary reals. Here $N$ bounds
the three sizes of the weighted family. The estimate concerns the
equations in its full coefficient space.

* The [universal matrix](../papers/sharp-periods/formal/PeriodHeight/Columns.lean)
  $M$ acts on individual monomial fields and label rates. Its Gram
  determinant is nonzero at a point of full row rank. The polynomial
  right inverse up to that determinant is $M^t\operatorname{adj}(MM^t)$.
* [A derivative weighted by its numerator](../papers/sharp-periods/formal/PeriodHeight/Numerator.lean)
  and [one monomial shift](../papers/sharp-periods/formal/PeriodHeight/Shift.lean)
  give every derivative directly in the truncation. A factor of two
  clears the halves in the divergence law.
* [`Height.integer_reduction`](../papers/sharp-periods/formal/PeriodHeight/Reduction.lean)
  works for arbitrary systems with integer polynomial data of total
  degree at most $a$ and sum of absolute coefficients at most $b$
  per entry. The reduced system and recovery matrix have coefficient
  sums at most $(16+r+a+b)^{7^r}$, with $r$ the number of states.
  The [comparison with $K(N)$](../papers/sharp-periods/formal/PeriodHeight/Majorant.lean)
  also includes the moving row and its product with the recovery matrix.

## Remaining geometric steps

The proofs use moment reduction directly. They do not identify
the resulting system with a Gauss–Manin connection, establish
regular singularities or bound the weighted graph over the entire
admissible locus. For general period pairings the bounded passage
from the original geometric data to tables of integrals is also needed.

## Verification

Run the [supplementary checks](Extensions.md#rebuild-and-replay)
from the repository root.

~~~sh
python scripts/check_extensions.py periods --replay
python scripts/check_extensions.py sharp-periods --replay
~~~

[Combined entry](../papers/sharp-periods/formal/PeriodResults.lean) ·
[Targets](../papers/sharp-periods/formal/targets.txt) ·
[Export checksum](periods-export.sha256)

On 19 December 2026, using Lean 4.35.0 on Windows, the audit of the
152 companion modules checked 181 targets and 3,195 supplementary
declarations, 72,770 including dependencies. The new modules were
built directly in import order with `autoImplicit=false` and
`warningAsError=true`. Only `propext`, `Classical.choice` and
`Quot.sound` were allowed. Lean's default kernel, `lean4lean`
and Nanoda all accepted the same 599,303,360-byte export. The checks
certify the stated propositions and their dependencies. Matching the
formal definitions and hypotheses to the manuscript requires separate
mathematical review.
