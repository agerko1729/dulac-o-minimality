# Lean proofs for the period paper

[Proposition 2.1](../paper.tex#L451) on effective sharp o-minimality of the
polydisc expansion and the expression bound of [Proposition 2.3](../paper.tex#L553)
for Legendre ovals have Lean proofs. The bounds cover Legendre families
with arbitrarily many real parameters and semialgebraic branch restrictions.
Each of the three languages admits effective sharp cell decomposition
with its own definable cells. [Theorem 1.1](../paper.tex#L100) for general
algebraic periods is partially formalized.

## What to check first

[`PeriodResults`](PeriodResults.lean) imports every result in this
supplement. The [verification record](../../../docs/SharpPeriods.md)
gives the scope of each construction and the checks on the combined export.

| Additional result | Proof guide |
| --- | --- |
| One sharp filtration with the stated bounds for all three presentations and integrals | [Realized.verified](PeriodRealized.lean) · [Scope and estimates](PeriodRealized/README.md) |
| Two classes of smooth absolute periods that generate the parameter integral language | [Projective periods](PeriodCyclic.lean) · [Affine periods](PeriodSphere.lean) · [Converse.verified](PeriodConverse/Language.lean) |
| Absolute and relative forms given in local coordinates | [Coordinate and coefficient graphs](PeriodIntrinsic/README.md) · [Rational forms](PeriodForms/README.md) |
| Cocycle pairings on finite diagrams | [Diagram.Charted.verified](PeriodDiagramAtlas.lean) · [Total homology](PeriodDiagram.lean) · [Bounded fillings](PeriodFilling.lean) |
| The numerical bounds for integral graphs, convergence and zero sets | [Witness.verified](PeriodWitness/Theorem.lean) · [Templates.tree_verified](PeriodTemplates/Tree.lean) |
| The numerical bounds for transported periods from closed relative forms | [Stokes.sharp_verified](PeriodIntegration.lean) · [Stokes on singular chains](PeriodStokes/README.md) · [Elementary Hardt bound](PeriodElementary/README.md) |
| A common uniform bound for semialgebraic integral graphs and absolute convergence in arbitrary dimension | [IntegralClaims](PeriodIntegral.lean) |
| A sharp filtration for embedded pairs with compatible transported integration pairings | [SharpClaims](PeriodPairing.lean) · [Uniform Hardt triviality](PeriodTriangulation/README.md) |
| Regular singularities and quasi-unipotence from arithmetic nilpotence | [Transverse equations](PeriodKatz/README.md) · [Specialization and rationality](PeriodSplit/README.md) |
| Quantitative disc covering and elimination over integer polynomials | [Disc estimates](PeriodPacking/README.md) · [Eventual signs](PeriodElimination/Uncounted.lean) |
| Quantified domains, transported zero-forms and exact relative one-forms | [PeriodDomains](PeriodDomains/README.md) |
| Polynomial integrals on the line and a reduction of general semialgebraic integrals to weighted volumes | [PeriodVolumes](PeriodVolumes/README.md) |
| Differentiation of actual inverse square root moments and vanishing of vertical relations | [PeriodTransport](PeriodTransport/README.md) |
| Generic polynomial lifts, finite systems, elimination of curvature and recovery of the weighted volumes | [Differential equations and degree bounds](../../../docs/SharpPeriods.md#flat-equations-for-weighted-volumes) |
| Integer flat equations with elementary bounds on variable counts, degrees and absolute coefficients | [BoundedClaims](PeriodHeight/Theorem.lean) · [Arithmetic estimates](../../../docs/SharpPeriods.md#equations-over-the-integers) |
| Euler identities, quadratic exchanges and nilpotence modulo primes | [GKZ equations](PeriodGKZ/Theorem.lean) · [Arithmetic model](PeriodNil/README.md) · [Joint theorem](PeriodBridge/Arithmetic.lean) |
| A graph bound over the full admissible coefficient locus in one variable | [Root equations](PeriodRoots/Theorem.lean) · [Flat logarithmic systems](PeriodDlog/Family.lean) |
| Projective alterations with bounded orders and polynomial chart data | [Alterations](PeriodAlteration/README.md) |
| Graph bounds from regular singular equations and logarithmic lattices | [Boundary criteria](PeriodGeometry/README.md) · [Integral reduction](PeriodBridge/Theorem.lean) |
| Simplicial and relative singular comparison, transport and polynomial pairings | [Cycle proofs](PeriodCycles/README.md) |

## Polydisc and Legendre languages

The root library [SharpPeriods](../../../SharpPeriods.lean) uses Mathlib.
This directory adds the results that use the root SharpLN library.
The two joint theorems in [`PeriodFiltration`](PeriodFiltration.lean)
take no hypotheses. `SharpPeriods.Boxes.verified` proves `Boxes.Claims`,
and `SharpPeriods.Boxes.cells_verified` proves `Boxes.CellClaims`.

| Result | Lean statement | Scope |
| --- | --- | --- |
| Proposition 2.1 | [`Boxes.proposition_2_1`](PeriodFiltration.lean) | The expression filtration $\Psi$ exhausts the sets definable in the polydisc language over real parameters. It has effective polynomial bounds on components in all dimensions and on unary interval partitions. |
| [Lemma 2.2, reduct and cell decomposition](../paper.tex#L493) | [`Boxes.sharp_reducts`](PeriodFiltration.lean), [`Reduct.Sharp.cells_in`](PeriodBoundaries.lean) | For any generator class within the rescaled $\Psi$ budget, a filtration of exactly that expansion has sharp cells and retains the original costs. |
| Proposition 2.3 | [`Legendre.graph_cost` and `Legendre.proposition_2_3`](../../../SharpPeriods/LegendreCost.lean) | The graph has expression cost at most $(11,4d+8)$, hence also $(259,4d+30)$. [`Boxes.legendre_cost`](PeriodPsi.lean) transfers the whole proof to $\Psi$. |
| Legendre substitutions | [`Boxes.ovalFamily_cost`](PeriodFamilies.lean) and [`Boxes.families_effective`](PeriodFiltration.lean) | For $b$ real parameters and positive sign budget $D$, one sharp filtration charges every such graph $(b+16,D)$. |
| [§4.6, index-zero obstruction](../paper.tex#L2890) | [`index_zero_obstruction`](../../../SharpPeriods/Partition.lean), [`partition_exists`](PeriodPartitions.lean) | Double-exponential lower bound and existence of finite common cylindrical partitions for the quadratic example. |
| [§4.7, assembly and rescaling](../paper.tex#L2957) | [`Boxes.assembly`](PeriodAssembly.lean), [`Boxes.degree_budget`](PeriodDegree.lean), [`Boxes.sharp_of_presentations`](PeriodFiltration.lean) | Assembly requires a costed value relation over each realized region. The resulting generator bound suffices for sharp decomposition in the reduct. |

Names in the table are relative to `SharpPeriods`. There are three
first-order languages, all with ordered ring operations. They name,
respectively, the tuple and exponential graphs, the one-parameter
polynomial Legendre graphs, and the semialgebraic Legendre families.
[`Language.definable_iff`](PeriodLanguage.lean) proves exhaustion for each
language by the generated filtration. `Boxes.Effective` includes a
monotone primitive recursive exponent $e$ and a primitive recursive list
of coefficients for the bound $(D+2)^{e(F)}$.

`Boxes.Claims` additionally gives **one ambient LN-exponential filtration**
retaining all three types of costs. Its
[`SharpFiltration` fields](../../../SharpLN/SharpStatement.lean)
include effective sharp cylindrical cell decomposition.

## Decomposition inside each language

`Boxes.CellClaims` gives three filtrations with a common primitive
recursive bound $G$. The [`Reduct.Sharp` fields](PeriodReduct.lean)
include retention of every expression cost, all sharp operations,
first-order exhaustion, the degree-zero convention, component bounds
and sharp cells. For $N>0$ inputs of cost $(F,D)$,
[`Sharp.cells_in`](PeriodBoundaries.lean) gives a compatible cylindrical
partition of the whole space with at most $(N+D+2)^{G(F)}$ cells.
Each cell has cost at most $(G(F),(D+2)^{G(F)})$. It is definable in
the given language, as are the graphs of all finite walls at every
level of its recursive description.

The proof starts with an ambient filtration already admitting sharp
decomposition. [Restrict it](PeriodSelection.lean) to sets expressible
in the smaller language and reserve degree zero for constant truth
values. Over a regular base, [sorting heights by rank](PeriodWalls.lean)
proves that every wall is expressible. Its graph is a union of
components of one contributing input. An ambient decomposition of
that single set therefore bounds the cost of the graph independently
of the rank and the number of inputs. The
[induction on arity](PeriodCells.lean) uses these walls to construct
new cells inside the reduct. Projection and one-sided interval tests
recover their bases and finite boundary graphs.

This establishes the application of Lemma 2.2 to the expansions
considered here. It does not prove the lemma's general implication
from effective sharpness alone for an arbitrary structure.

## The elliptic integral and the improved bound

[`Legendre.oval`](../../../SharpPeriods/Legendre.lean) adds the two sheet
integrals of $q\,dx/y$ on $y^2=x(x-1)(x-v)$, with increasing $x$ on the
upper sheet. For $0<v<1$, `oval_eq` proves integrability of the upper
integrand and the identity $I=4qK(v)$. The lower integrand is its negative.
`angular` proves integrability in the defining integral for $K$ and
removes its endpoint singularity by $u=\sin t$. `picard_fuchs` proves
differentiability twice and the equation
$v(1-v)K''+(1-2v)K'-K/4=0$ for every real $v<1$.

The Lean proof uses reduction of order. The angular kernel has positive
real part on the complex unit disc, giving a
[zero-free holomorphic solution](../../../SharpPeriods/LegendreComplex.lean).
With $a(x)=K(0)^2/((1-x)K(x)^2)$, let $p$ be a holomorphic primitive of
$(a(x)-1)/x$ after removing the singularity at zero. The
[weighted Wronskian](../../../SharpPeriods/LegendreReflection.lean) is
constant. Consequently $K(1-x)/K(x)$ is a real affine function of
$p(x)+\log x$ on $(0,1)$.

Put $x=2z/3$ and $B=xK'(x)$. The
[five holomorphic entries](../../../SharpPeriods/LegendreChain.lean)
are $(1-x)^{-1}$ and a common nonzero multiple of $K,B,Kp,Bp+Ka$.
On $|z|<5/4$ they are bounded by six. Their polynomial Euler rules
meet level eight, including the sum of coefficient norms. The two
charts $v=x$ and $1-v=x$ use the same tuple. In each chart the
tuple graph and exponential graph cost one unit of degree apiece.
The two polynomial equations cost at most $d$ and $d+2$.
Projection drops the auxiliary variables, and union adds the chart
degrees. The input polynomials have arbitrary real coefficients and
degrees at most $d\ge1$.

## From tuples to all expressions

[`Boxes.Tuple`](PeriodBoxes.lean) uses the real box and bounded holomorphic
extension of [§2.1](../paper.tex#L424). The variables of each rule are
the arguments followed by the tuple entries. For each differentiation
variable the coefficient norm sums over all outputs.
[`Tuple.presentation`](PeriodChains.lean) adds coordinate functions as
chain states and accounts for the extended radius in the ordinary
derivative rules. [`Tuple.test_cost`](PeriodTests.lean) enforces equality
of all output coordinates with one quadratic sum of squares.

[`regraded_filtration`](PeriodFiltration.lean) applies the
[SharpLN theorem](../../../SharpLN/MainTheorem.lean)
and changes the degree scale by $(3D)^{q(F)}$, with
$q(F)=4(F+3)(1000^{F+2}+2)$. Degree zero stays zero. Superadditivity
allows a single change of scale for the entire expression, including
nested intersections and unions.

[`ovalFamily`](PeriodFamilies.lean) accepts a relation between the $b$
parameters and the two real slots $v,q$. It returns the value of
`Legendre.oval` only for $0<v<1$. A sign budget $D$ bounds both the
number and the maximum degree of the test polynomials. The
[budget in §1.1](../paper.tex#L237) suffices. The statement also
allows multivalued relations. The cost of the relation in the three
variables $(I,v,q)$ is at most $(15,16)$. This supplies the required
[`Cellwise`](PeriodAssembly.lean) input, with $A=b+16$, for the
[expression bound of §4.7](../paper.tex#L2984).

## Partition lower bound and remaining gaps

For $n=k+2$ slots the $n^2$ node tests use all ordered pairs. The
diagonal tests impose $x_j=1/2$ and the other tests impose
$x_j=4x_i(1-x_i)$. The fiber of test $P$ is defined by
$z(z-1)=zP=0$. A partition is an equivalence relation. Projection
maps each class onto a whole class at the preceding level, and the
one-dimensional classes are preconnected. Compatibility means
constant fiber cardinality for each node.

`partition_lower_bound` proves there are at least $2^{2^k}$ top classes
in every finite such partition. `index_zero_obstruction` proves eventual
strict excess over $L_0(2^{20}+N)$ for any fixed quartic size estimate
$N\le C(n+1)^4$. The size estimate is an input. The conclusion concerns
the required common partition and gives no lower bound on optimal
period graph costs. `partition_exists` supplies finite compatible
partitions from a cylindrical sign refinement.

The [simultaneous theorem](../../../docs/SharpPeriods.md#realized-periods)
supplies the numerical bounds for the three types of period input
and semialgebraic integrals. The remaining step is identification
with the unrestricted algebraic period language in Theorem 1.1.

## Rebuild and replay

Use Python 3.11 or later, the [root Lean toolchain](../../../lean-toolchain),
the [pinned dependencies](../../../lake-manifest.json), `leanexport` and
`leanchecker`. Run from the repository root.

~~~sh
python scripts/check_extensions.py periods --replay
python scripts/check_extensions.py sharp-periods --replay
~~~

The [script](../../../scripts/check_extensions.py) builds the second
group against the SharpLN sources in the same checkout.
The [audit](../../../scripts/AuditAdditions.lean) checks module coverage,
the target declarations and transitive axiom dependencies. The replay
checks the [root targets](../../../docs/period-targets.txt) and
[companion targets](targets.txt) with Lean's kernel.
