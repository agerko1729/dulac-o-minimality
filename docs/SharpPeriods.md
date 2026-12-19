# Algebraic periods in Lean

[Theorem 1.1 of the manuscript](../papers/sharp-periods/paper.tex#L100)
is proved for the [language of realized periods](#realized-periods).
The unrestricted algebraic Gauss–Manin language remains open.
The graph and zero bounds hold simultaneously for the paper’s
three types of presentations and for semialgebraic parameter
integrals. The names below are relative to `SharpPeriods`.
The [proof guide](../papers/sharp-periods/formal/README.md) also
covers the polydisc and Legendre languages and the lower bound
on cylindrical partitions.

## Realized periods

[`Realized.verified`](../papers/sharp-periods/formal/PeriodRealized.lean)
gives one effective sharp filtration with effective sharp cell
decomposition on the expansion by explicit projective periods,
direct periods given in local coordinates and the periods of
supplied finite diagrams. Both real coordinates of complex
periods are allowed. The result also holds with just the explicit
[projective](../papers/sharp-periods/formal/PeriodCyclic.lean) or
[affine](../papers/sharp-periods/formal/PeriodSphere.lean) families
as generators. All three expansions define exactly the same sets as
the parameter integral language, with real parameters.

For the size $N$ and sign budget $D$, the simultaneous bounds are
$$
F_\Psi,F_\Omega\le A,\qquad
D_\Psi\le(A+3)(D+A+2)^{1000^{b+a+2}},\qquad
D_\Omega\le D .
$$
Here $A=K(N)$, or $A=L_0^{\circ 630}(2^{20}+N)$.
For a polynomial of degree at most $d$ the number of components of
its zero set along a branch is at most $(D+d+2)^{G(A)}$,
with the same primitive recursive $G$ across all the presentations.
The estimates do not depend on the initial cycle class. Quantified
cuts have a separate bound using the number of auxiliary variables.

There are two independent constructions for the converse inclusion.

* [`Cyclic.complex_verified`](../papers/sharp-periods/formal/PeriodCyclic/Theorem.lean)
  uses smooth projective hypersurfaces. The certificate checks the
  polynomial equation, properness, the fiber Jacobians, the regular
  form in projective charts, the cycle, its transport and its value
  in the integration pairing.
* [`Sphere.verified`](../papers/sharp-periods/formal/PeriodSphere/Results.lean)
  uses covers of affine quadrics. Lean proves smoothness over the
  slot ring and finiteness and étaleness over the open quadric.
  It constructs integer cycles using the signed orthants and proves
  holomorphicity and transport on the stated complex domains.

[Regularized moments](../papers/sharp-periods/formal/PeriodConverse/Language.lean)
recover semialgebraic volumes and absolute integrals, including
their convergence loci, by definable limits. In the other direction,
triangulation expresses the periods as finite linear combinations of
integrals on the path components of sign cells.

## Examples and reductions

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

## Scaling, exchange and arithmetic nilpotence

[GKZ.bounded_volume](../papers/sharp-periods/formal/PeriodGKZ/Theorem.lean)
strengthens the integer result. In the following formulas $u$ is the
moment with numerator $x^\beta$. Write $s_{j,a}$ for the coefficient
of $x^a$ in label $j$, including the roof as a label. On the generic
locus the true moments satisfy

$$
\begin{aligned}
\sum_a s_{j,a}\,\partial_{j,a}u &= -u/2,\\
\sum_{j,a} a_i s_{j,a}\,\partial_{j,a}u &= -(\beta_i+1)u,\\
\partial_{j,a}\partial_{k,b}u &= \partial_{j,c}\partial_{k,e}u
  &&(a+b=c+e).
\end{aligned}
$$

The [exchange proof](../papers/sharp-periods/formal/PeriodGKZ/Exchange.lean)
passes each derivative's monomial factor into the numerator. It
justifies interchange of the derivatives even when the new numerator
exceeds the state cutoff. [Elimination](../papers/sharp-periods/formal/PeriodGKZ/Iteration.lean)
enforces the identities on the system itself as
[polynomial equalities](../papers/sharp-periods/formal/PeriodGKZ/Laws.lean).
Deleted states have Euler weight zero. The improved denominator and
matrix degree bound is $3^r(1+2qr)$. Replace $7^r$ by $6^r$ in the
coefficient estimate for the reduction. The same 17 iterations of
$L_0$ still bound the full integer data.

[Bridge.arithmetic_volume](../papers/sharp-periods/formal/PeriodBridge/Arithmetic.lean)
puts three properties on **one system** for the volume.

* The retained moments extend to complex horizontal germs on the
  admissible part of the principal open. The scalar output is real
  analytic there. [Compact graph estimates](../papers/sharp-periods/formal/PeriodBridge/Compact.lean)
  are uniform in the solution and the output row of bounded degree.
* Its complexification has a [finitely generated differential ring](../papers/sharp-periods/formal/PeriodNil/README.md)
  in which the coordinate $p$-curvatures are nilpotent modulo each
  odd prime $p$. For each coordinate one exponent works for all such
  primes and all rows. The exponent is existential.
* A [projective alteration](../papers/sharp-periods/formal/PeriodAlteration/README.md)
  covers the principal open, including approaches to infinity.
  Primitive recursive functions bound the number of charts, dimensions,
  orders, polynomial degrees and coefficient norms.

## A full one-variable graph theorem

[Roots.full_verified](../papers/sharp-periods/formal/PeriodRoots/Theorem.lean)
bounds the Ψ graph of the universal weighted integral for **every**
admissible univariate coefficient tuple. For each degree and label
count the proof gives one format and one degree. This result gives
no numerical upper bound on those two integers.

1. [Flat logarithmic systems](../papers/sharp-periods/formal/PeriodDlog/Family.lean)
   with constant Hermitian residues on a full-rank affine hyperplane
   arrangement have uniform graph bounds for horizontal solutions.
   Order the absolute values of homogeneous linear forms and use
   ratios of successive forms in compact charts. The residues along
   the coordinate planes remain Hermitian. Solutions are used only
   on the regular locus.
2. The [moving-root equations](../papers/sharp-periods/formal/PeriodRoots/Flow.lean)
   are of this type. Differentiating the actual integrals and translating
   the integration variable with one root cancels an apparent double
   pole. [Interpolation](../papers/sharp-periods/formal/PeriodRoots/Interpolation.lean)
   recovers the original numerator.
3. [Polynomial charts](../papers/sharp-periods/formal/PeriodRoots/Charts.lean)
   cover all generic real inputs, including pairs of nonreal conjugate
   roots. [Continuity and graph closure](../papers/sharp-periods/formal/PeriodBridge/Closure.lean)
   include degree drops, multiple roots and zero labels. This last
   step works in arbitrary fiber dimension.

## Semialgebraic integrals in arbitrary dimension

[Bridge.integrals_verified](../papers/sharp-periods/formal/PeriodIntegral.lean)
proves that a single monotone function bounds both the format and degree
in $\Psi$ of the absolute-convergence locus and the graph of the integral
there. The argument allows unbounded fibers and alternating quantifiers.
Its inputs are the maximum number of simultaneous real variables and
bounds on the number and degree of the distinct sign tests for the
integrand graph. Coefficients of those tests are arbitrary reals.

[Bridge.volumes_verified](../papers/sharp-periods/formal/PeriodIntegral.lean)
also gives a graph bound on the **whole** admissible coefficient locus
for the universal weighted family in any dimension and any positive
degree cap. Both results are unconditional. This proof chooses a finite
scale for each system and takes maxima over bounded triples of sizes.
It establishes existence and uniformity of the bound.

The [arithmetic proof of regularity](../papers/sharp-periods/formal/PeriodKatz/README.md)
transports nilpotence to the transverse Euler derivation. It rules out
positive pole slopes and proves a Fuchs relation of order at most the
rank with rational indicial roots. The
[specialization and rationality argument](../papers/sharp-periods/formal/PeriodSplit/README.md)
uses reduction at large primes. These results imply quasi-unipotence
of the actual local monodromy and yield a logarithmic cover of the
whole principal open. Horizontality of the moments, graph closure and
the volume reduction finish the integral proof.

### The explicit bound

Write $U_j(N)=L_0^{\circ j}(2^{20}+N)$. The previous existence
argument can now be made effective.

1. [Integer polynomial root gaps](../papers/sharp-periods/formal/PeriodGaps.lean)
   bound the projection and lifting charts. A
   [Hermann bound](../papers/sharp-periods/formal/PeriodGauges/WindowBound.lean)
   bounds the rational gauge degrees. The
   [combined count](../papers/sharp-periods/formal/PeriodCounts.lean)
   places the discrete data within $U_{100}(N)$.
2. [The cover condition](../papers/sharp-periods/formal/PeriodWitness/Formula.lean)
   is a real sign formula with one free scale. Its quantified variables
   include the coefficients of the local charts and gauges. The
   [integer cutoff](../papers/sharp-periods/formal/PeriodLogic/Cutoff.lean)
   replaces the compactness witness and gives a scale within $U_{119}(N)$.
3. [`Witness.verified`](../papers/sharp-periods/formal/PeriodWitness/Theorem.lean)
   gives $U_{223}$ for the dense weighted graph, $U_{225}$ on the
   full admissible locus and $U_{252}$ for general integral graphs
   and absolute convergence, with the variable and test caps above.
4. [`Templates.tree_verified`](../papers/sharp-periods/formal/PeriodTemplates/Tree.lean)
   takes a syntax-tree description of the integrand graph and an
   independently charged parameter-and-slot relation. For the integral
   graph and convergence locus it gives the paper’s $K(N)$, the
   analytic degree $(K(N)+3)(D+K(N)+2)^{1000^{b+a+2}}$ and degree $D$
   in one effective sharp filtration of the integral language.
   [`Templates.verified`](../papers/sharp-periods/formal/PeriodTemplates/Theorem.lean)
   also gives the smaller $U_{255}$ and allows quantified cuts.
   The sharp filtration supplies effective cell decomposition and
   polynomial bounds for the connected components of zero sets.

## Transported integration pairings

[`Stokes.sharp_verified`](../papers/sharp-periods/formal/PeriodIntegration.lean)
proves the numerical period bounds with either $K(N)$ or $U_{498}(N)$.
Here $N$ bounds the dimension, ambient arity and sign descriptions of
the embedded pair, the validity guard and the coefficient graphs.
Both results allow flat classes and path-independent scalar branches.

* For [`Stokes.Given`](../papers/sharp-periods/formal/PeriodStokes/Periods.lean)
  the input consists of ambient forms locally $C^1$ along the pertinent
  loci. The relative differential identities are tested on analytic
  germs there. [Stokes’ theorem](../papers/sharp-periods/formal/PeriodStokes/README.md)
  and comparison of tame and ordinary relative singular homology
  construct the unique integration pairing.
* For [`Triangulating.Embedded`](../papers/sharp-periods/formal/PeriodTriangulation/Input.lean)
  a specified pairing must agree with the integrals on tame chains.
  This version needs continuity along the fibers and does not require
  ambient differentiability of the forms.

[Quantitative Hardt triviality](../papers/sharp-periods/formal/PeriodElementary/README.md)
supplies simultaneous triangulations, even for unbounded or empty
fibers. The [cycle comparison](../papers/sharp-periods/formal/PeriodCycles/README.md)
uses finite representatives with unrestricted complex coefficients.
The graph degree in $\Psi$ is at most $(A+3)(D+A+2)^{1000^{b+a+r+2}}$,
where $A$ is the chosen format and $r$ counts quantified coordinates.
The degree in the sharp filtration is $D$.

## Chart and diagram inputs

* [`Forms.lists_verified`](../papers/sharp-periods/formal/PeriodForms/README.md)
  covers polynomial quotient forms on nonvanishing patches with
  $U_{509}$. Compatibility is intrinsic to the fiber.
* [`Intrinsic.branches_verified`](../papers/sharp-periods/formal/PeriodIntrinsic/Branches.lean)
  covers chart lists with separate descriptions of the coordinate
  maps and form coefficients. It evaluates a closed form, or the
  relative difference with a primitive on the closed subspace.
  [Independence of representatives](../papers/sharp-periods/formal/PeriodIntrinsic/Independence.lean)
  allows an ambient smooth partition of unity without charging its
  complexity. The graph cost is derived from the chart data on tame
  simplices. The smaller bound for this case is $U_{542}$.
* [`Diagram.Charted.verified`](../papers/sharp-periods/formal/PeriodDiagramAtlas.lean)
  handles weighted face maps, the diagram cocycle and a class
  transported in total homology. A [uniform filling theorem](../papers/sharp-periods/formal/PeriodFilling/Results.lean)
  supplies controlled semialgebraic fillings of ordinary boundaries.
  [The diagram proof](../papers/sharp-periods/formal/PeriodDiagram.lean)
  constructs the unique pairing on the total homology of ordinary
  singular chains. For rational weights,
  [`Diagram.homology_verified`](../papers/sharp-periods/formal/PeriodDiagramHomology.lean)
  identifies this calculation with rational semialgebraic diagram
  homology tensored with $\mathbb C$, including the pairing and
  agreement over paths. The smaller format is $U_{630}$ for chart lists.

## Remaining step

[`Realized.intermediate`](../papers/sharp-periods/formal/PeriodRealized.lean)
applies to any first-order language containing the explicit
projective graphs and contained in the analytic structure.
It needs no costs for the additional generators. The theorem for the
specified language discharges both inclusions. For the unrestricted
$\mathbb R_{\mathrm{per}}$ in the paper, a general algebraic pair
on a Gauss–Manin stratum need not come with a diagram. Identifying
its algebraic de Rham section and flat transport with a presentation
covered by the formalization remains open.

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
915 companion modules checked 574 targets and 21,522 supplementary
declarations, 120,589 including dependencies. The new modules were
built directly in import order with `autoImplicit=false` and
`warningAsError=true`. Only `propext`, `Classical.choice` and
`Quot.sound` were allowed. Lean's default kernel, `lean4lean`
and Nanoda all accepted the same 1,106,004,199-byte export. The checks
certify the stated propositions and their dependencies. Matching the
formal definitions and hypotheses to the manuscript requires separate
mathematical review.
