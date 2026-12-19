# Effective sharp o-minimality of the LN exponential structure

[Main theorems](../SharpLN/MainTheorem.lean) · [Filtration fields](../SharpLN/SharpStatement.lean) · [Independent statement checks](../SharpLNAudit.lean) · [Manuscript](../papers/sharp-ln/paper.pdf) · [Review](../papers/sharp-ln/REVIEW.md)

**Start with `sharp_ln_exp_original`.** It has no hypotheses. It proves effective sharp o-minimality and sharp cylindrical cell decomposition for the first-order expansion of the real field by real log-Noetherian graphs and unrestricted exponentiation. The formulation includes real parameters. The proof takes a different route from the manuscript in several places, described below. It is independent of the Pfaffian conventions (147)–(148). The separate [SharpPfaffian development](SharpPfaffian.md) proves Theorem 1.1 on the paper's reading of those conventions.

## The statement

There is one assignment $A$ of format and degree to sets, and there are monotone primitive recursive functions $E,U:\mathbb N\to\mathbb N$. They are fixed before the sets, real parameters and presentations are chosen. Write $P_F(D)=(D+2)^{E(F)}$.

- The sets admitted by $A$ are exactly the first-order definable sets. A polynomial zero locus in $n$ variables costs $(n,\deg p)$. The exponential graph costs $(2,1)$. A real LN graph of arity $a$ and original graph charge $k$ costs $(\max\{2,a,k\},1)$.
- Enlargement of indices is free. Complement and projection deleting the last coordinate preserve both indices. A cylinder at either end costs one unit of format. A nonempty finite union or intersection costs the maximum format and sum of degrees.
- Any set of cost $(F,D)$ has at most $P_F(D)$ connected components, in every dimension. In dimension one it admits a partition into at most that many intervals or points.
- For $N\ge 1$ sets of cost $(F,D)$ in the same space there is a compatible cylindrical decomposition of the **whole space** into at most $P_F(N+D)$ cells. Each cell costs at most $(U(F),P_F(D))$, independently of $N$.
- The [coefficient list](../SharpLN/PrimitivePolynomial.lean) of $P_F$ is primitive recursive in $F$. The same filtration charges [polynomial tests on LN chains](../SharpLN/OriginalTestCharges.lean) and [formulas](../SharpLN/OriginalFormulaCriterion.lean) as in Corollary 1.3.

An arbitrary [permutation of coordinates](../SharpLN/CoordinateArguments.lean) costs at most $(F+n,D+2)$. Cylindricity is relative to the fixed order of coordinates. [Recursive cylinders](../SharpLN/RecursiveCylinders.lean) give a partition at every projection level and first-order definable continuous finite endpoints. [The empty family](../SharpLN/SharpComparison.lean) is also allowed when $n\le F$.

## Where to read the proof

These unconditional results are in [`SharpLN.MainTheorem`](../SharpLN/MainTheorem.lean). The namespace is `SharpLN`.

| Manuscript | Declaration | What it bounds |
|---|---|---|
| Lemma 2.1 | `factored_fiber_bound` | Every fiber in every dimension |
| Theorem 3.1 | `ordinary_bound` | Regular zeros on ordinary polydiscs |
| Theorem 4.1 | `annular_regular_zeros`, `annular_multiplicities` | Regular zeros and total isolated multiplicity on arbitrary normalized products |
| LN cells | `cell_multiplicities`, `tuple_multiplicities` | Intrinsic isolated zeros on cells with variable radii and point coordinates |
| Products of generators | `original_products` | Components after sign conditions and continuous images |
| Theorem 1.2 and Corollary 1.3 | `sharp_ln_exp_original` | Sharp operations, generator charges, components, cells and formulas |
| First-order consequence | `ln_exp_o_minimal` | Unary interval partitions over arbitrary real parameters |

The dependency order is the fiber lemma, the ordinary estimate, the regular annular estimate, real chart estimates, and the sharp filtration. The multiplicity bound is a separate consequence of the regular estimate. Intermediate files often state implications to separate the steps. [The main file](../SharpLN/MainTheorem.lean) supplies their inputs.

## Lemma 2.1

For dimensions $m,q$ there is a primitive recursive exponent $e(m,q)$. If the perturbation size $\eta$ is at most the [positive threshold](../SharpLN/FlagThreshold.lean) for dimension $k$ and angle $0<b\le1$, every fiber has at most $(D+2)^{e(m,q)}$ points. The exponent is independent of $b$. The threshold has a primitive recursive inverse bound when $1/b$ has an integer upper bound.

The [input](../SharpLN/SemialgebraicFibers.lean) is a locally closed set with smooth embedded tangent charts, a compact container, $dH=AB$, an operator error bound on $A-I$, and the stated rank and angle conditions. The projection $L$ only needs to be a contraction. The piece, container and graph of $B$ have sign budgets. $H$ need not have a sign budget.

1. [Pure-power equations](../SharpLN/PolyGrid.lean) $x_i^N=Q_i(x)$ with $\deg Q_i<N$ have at most $N^m$ solutions. Polynomial evaluation on any finite sample is onto by interpolation and factors through a span of at most $N^m$ monomials.
2. Adding $t\sum x_i^{N+1}$ gives such a system at every local minimum. [Persistence on small balls](../SharpLN/StrictMinima.lean) proves the bound $(D+2)^m$ for [strict local minima](../SharpLN/PolyMinima.lean) of any degree-$D$ polynomial.
3. For sign tests $p_i$, group points by the number $r$ of tests that are nonzero. This level is $e_{r+1}=0,\ e_r>0$ for the elementary symmetric functions of the $p_i^2$. Signs are locally constant there. [Separation of compact components](../SharpLN/CompactSeparation.lean) and a [deformation of orders $t$ and $t^2$](../SharpLN/LevelMinima.lean) bound the number of components of each level. Summing yields [$(D+1)(2D^2+3)^m\le(D+2)^{3m+1}$](../SharpLN/PolyLevels.lean) for **any** Boolean sign condition. This also controls [continuous images and isolated incidence points](../SharpLN/PolyIncidence.lean).
4. For $k=0$ the charts isolate each point. For $k=1$ local invertibility and the [topology of maps to the line](../SharpLN/ExpCrossingTop.lean) give at most one preimage per connected component. Both fiber bounds are $(D+2)^{3m+1}$.

For the higher-dimensional proof, [`Delineation.survey`](../SharpLN/RootBudget.lean) uses at most $2(d+1)$ tests of degree at most $4(d+1)L$ for a degree-$d$ univariate polynomial with coefficient polynomials of degree at most $L$. Their vanishing pattern detects nullification, degree drops and the number of distinct complex roots. The [Gram determinant](../SharpLN/RootMatrix.lean) tests whether $p$ divides $qp'$ for a nonzero polynomial $q$ of degree less than a specified threshold. [Persistence](../SharpLN/RootPersistence.lean) follows from the product formula without assuming simple roots. [Pairwise products](../SharpLN/RootCoincidence.lean) preserve root coincidences. [Thom's lemma](../SharpLN/Thom.lean) and the [one-sided sign rule](../SharpLN/SideSigns.lean) give a [connected lifting step](../SharpLN/SignTower.lean). This proves two quantitative statements.

- [Projection](../SharpLN/Elimination.lean) of a sign condition of cost $D$ from $n+1$ real variables to $n$ variables has cost at most $(D+2)^{10^{n+1}}$.
- [Smooth decomposition](../SharpLN/PolynomialPatches.lean) in $n$ variables uses at most $(D+2)^{(10^n+2)(3n+1)}$ disjoint connected sign-invariant pieces. The same bound holds for their costs. Each piece is locally the full zero set of a fixed polynomial tuple with independent differentials. A [polynomial barrier](../SharpLN/RegionBarrier.lean) is positive on it and vanishes on its frontier in its closure. No regularity of the original zero loci is assumed.

The higher-dimensional argument uses a compact arrangement of regular cuts and signed counts. Here are the steps that prevent dependence on an uncontrolled number of signs.

1. [Reduce to smooth patches](../SharpLN/SmoothRegularReduction.lean). Move a finite fiber sample to a common nearby value so that all points lie in full-dimensional patches. [Clip each patch](../SharpLN/SmoothInitialClip.lean) by a regular positive level of its barrier, keeping the sample in the interior.
2. [Choose finite sets of rays](../SharpLN/StrictPalettes.lean) in one positive half-space. For each active set of cuts, a new ray avoids the tangent image together with every possible earlier span. [Homogenizing the failed separation test](../SharpLN/ClearanceOpen.lean) on a compact sphere proves openness under the preceding angle bound. This argument allows projected ranks to change.
3. [Shift polynomial levels](../SharpLN/LayerBands.lean) so the next choice works throughout each **closed** sign region and all vanishing cuts cross transversely. [Layer costs](../SharpLN/LayerCosts.lean) count individual tests. [Realized faces](../SharpLN/SmoothWordCount.lean) are counted by the ordered active indices, their orientations and polynomial sign regions. Neither estimate pays for all subsets of the cut list.
4. [Cancel signed counts](../SharpLN/ArrangementBound.lean) on the cones attached to these faces. Across a regular boundary, paired local branches cancel the jump. Lines avoiding the images of two simultaneous boundary equalities are dense. Far enough in the negative direction the signed count vanishes. The terms coming from the interior have weight $+1$. Bound the other terms by the [lower-dimensional induction](../SharpLN/SmoothFaceCount.lean) and use openness to reach all targets.

The [clipping reduction](../SharpLN/SmoothBuildFibers.lean) combines these bounds. This proof avoids a stratified Stokes theorem. The [alternative reduction by test functions](../SharpLN/TestBoundary.lean) retains a boundary hypothesis and is unused by the main result.

## The ordinary estimate

[`ordinary_of_fibers`](../SharpLN/LNExpReduction.lean) needs only the fiber lemma. The proof realifies the differential equations, works in [small boxes](../SharpLN/OrdinaryBoxes.lean) and constructs the return map by a [convergent Lie series](../SharpLN/OrdinaryLieSeries.lean). [Tangency tests and dimension descent](../SharpLN/SmoothSupport.lean) give a semialgebraic support of primitive recursive cost on which the differential factors. The [projection step](../SharpLN/SmoothProjection.lean) supplies admissible pieces for the fiber lemma. All growth in the test degree remains polynomial.

This route does not use a trajectory multiplicity estimate. The library also gives a [separate finite-jet approach](../SharpLN/OrdinaryUniform.lean). Its existence argument by Noetherianity alone supplies no primitive recursive jet order.

## Annuli

For $0<a<1$, the graph $y=a/x$ over $a<x<1$ has [`GraphBudget` at most 15](../SharpLN/LongAnnuli.lean) with $\delta=1/2$. The test $p(z,a/z)$ of degree at most $d$ has total isolated vanishing order at most $2d$ on $a\le |z|\le1$. Zeros are isolated in the ambient complex plane. An identically zero function contributes no isolated zeros.

In $n$ complex variables, clearing the ordinary and reciprocal coordinates by a common denominator of degree at most $n$ gives numerators of degree at most $n+1$. [Real and imaginary parts](../SharpLN/ComplexPolynomialReal.lean) yield a sum of squares whose isolated zeros are strict minima. [The resulting exponent](../SharpLN/ComplexPolynomialAnnular.lean) is $(F+3)\,2F$ when $n\le F$. Zero inner radius means an omitted puncture. Inner radius one allows a circle at counting size one. There is no lower bound on positive inner radii. A [general rational graph](../SharpLN/ComplexPolynomial.lean) requires an additional degree bound on its numerators and common denominator.

For a general [holomorphic chain on a normalized product](../SharpLN/AnnularProduct.lean), $B$ bounds the dimension, chain length, extension gap cost, supremum and differential polynomials. The [transverse slices](../SharpLN/TransverseSlices.lean) and [one-strip change of variables](../SharpLN/StripCounting.lean) use smaller systems. The [strip grouping estimate](../SharpLN/StripGeometry.lean) depends on area and local cut counts, independently of the number of strips. The [degree induction](../SharpLN/AnnularRecursion.lean) descends in $(n+1)2^s$ where $s$ counts Euler coordinates. Its format update $(10^8 B)^{8B}$ has no width parameter.

For [phase equations on a cut](../SharpLN/PhaseCounting.lean), writing one Euler coordinate as a radius times a unit phase and introducing conjugate variables reduces regular crossings to a smaller system. [Affine perturbations](../SharpLN/RayPerturbation.lean) preserve any finite sample of regular zeros locally. Almost every perturbation gives regularity [along a real axis](../SharpLN/RayGeneric.lean) and [on a fixed cut](../SharpLN/RayBoundary.lean). [Following a real ray](../SharpLN/RayExit.lean) gives an alternative to winding numbers for regular zeros in a compact region with controlled exits.

The [annular theorem](../SharpLN/AnnularTheorem.lean) proves `curveReduction` for every input chain. In particular [`Annular.product_of_ordinary`](../SharpLN/ChartBounds.lean) turns any primitive recursive exponent for ordinary polydiscs into a primitive recursive exponent for all normalized products. The output exponent is chosen before the radii. Both bounds count **regular** zeros, with no lower bound on the Jacobian.

The proof differs from the analytic argument of §4. The following steps explain where modulus uniformity enters.

1. A finite sample on a punctured product survives [restriction to positive inner radii](../SharpLN/CurveReduction.lean). A single small affine perturbation keeps the sample size, makes the omitted-row system define a [regular complex curve](../SharpLN/CurveRankGeneric.lean), and makes the perturbed zeros regular.
2. [Local graph coordinates](../SharpLN/CurveSheets.lean), chosen by comparing slopes, and the transverse slice bound control a [finite measure on logarithmic depth](../SharpLN/CurveArea.lean). Planar images of the lateral moduli and height have controlled area.
3. [Translated copies of the measure](../SharpLN/ShiftedArea.lean) give a bound on an enlarged band from a bound on the original band. A [compact escape argument](../SharpLN/LateralEscape.lean) finds a missing lateral radius using the planar image estimates. This supplies the [two-cut count](../SharpLN/RayPair.lean). The proof needs no bound on the length of the depth interval.

The [multiplicity proof](../SharpLN/MultiAnnular.lean) first proves [local conservation](../SharpLN/MultiDegree.lean). For each compact isolating neighborhood, all sufficiently small regular target values have the same finite fiber size there. Such values are dense. To control the discriminant the proof allows both affine and constant perturbations, then restricts back to target shifts. The count is positive, depends only on the germ and equals one at a regular zero. An [enlargement](../SharpLN/MultiExpanded.lean) includes nearby roots even at the original counting boundary. A common shift for an arbitrary finite sample of disjoint neighborhoods bounds the total multiplicity.

For a [test of the boundary case](../SharpLN/DoubleAnnulus.lean), $(z-1)^2$ has one isolated zero, no regular zeros and multiplicity two on the unit circle. Lean uses the analytic definition by nearby fibers throughout. Equivalence with the length of a quotient of the local analytic ring is outside the proof. Punctured axes are omitted. Filling in a puncture would change the counting set.

## Original LN format

For an admitted graph of a function $f$ of $n$ variables, the charge is the integer ceiling of the sum of its format on the extended complex cell and $1/(1-\delta)$. The [recursive format](../SharpLN/RecursiveFormat.lean) and [minima](../SharpLN/FormatMinima.lean) follow Binyamini’s (18)–(19). They include the length-zero convention, the sum of the radius costs and the minimal chain and polynomial presentation cost. The coefficient norm is the sum of absolute values. The library covers rounding the chain separately or together with the output. [Theorem 1.2](../SharpLN/MainTheorem.lean) works simultaneously for those conventions.

[The admissible extension](../SharpLN/LegalExtension.lean) requires the **unscaled** radii to remain ordered on the extended base. The cell radius scaling uses $\lambda=1/\delta$, so $1/(1-\delta)=1+1/(\lambda-1)$. A [separately supplied continuation](../SharpLN/ChosenExtension.lean) may agree on the nominal prefixes. [Within-cell analytic germs](../SharpLN/RelativeGerms.lean) and the weighted derivatives are invariant under a change of representative. Point slots have zero weighted derivative. Reality is required on the nominal real domain. Ordinary discs include both real signs, while punctured discs and annuli use positive real coordinates.

[The language comparison](../SharpLN/RecursiveGraphs.lean) identifies the admitted graph symbols exactly. For the proof, [individual budgets](../SharpLN/IndividualFormats.lean) and [one final ceiling](../SharpLN/OriginalCost.lean) are also useful. Rounding conventions need not give equal numbers. Two [checked examples](../SharpLN/RoundingExamples.lean) illustrate the difference.

- With a length-zero output $1/2$ and $\delta=1/5$, recursive rounding gives graph charge 3. Delaying the ceiling gives 2.
- With radii $5/4,3/2$ and $\delta=4/5$, the cell has recursive cost 6. Its enlargement has radii $1,15/8$ and costs 5. The monotonicity in [Binyamini, Lemma 9](https://arxiv.org/pdf/2405.16963v1#page=10) can fail under separate recursive ceilings. The proof uses the format on the extension and does not invoke that inequality.

[Constant-modulus normalization](../SharpLN/ConstantProduct.lean) applies when there are no point fibers and each radius has constant absolute value on the enlarged base. It preserves the individual graph budget. Given $m>0$ graphs on the same such cell with a common extension and budget $k$, [`LN.real_graph_counts`](../SharpLN/GraphProducts.lean) transfers a finite sample of regular real zeros of a square system of degree $d$ to a normalized system of format $(m+1)k$ and degree $dk$. A primitive recursive exponent $E(B)$ for normalized counts therefore gives the exponent $(k+1)E((m+1)k)$ in the original test degree. No bound on the ratios of radii enters.

For variable radii, [`Walls.Approximation.charts`](../SharpLN/VariableProducts.lean) constructs buffered Laurent monomial charts from affine approximations of the logarithms of the radii. [Pullback](../SharpLN/FramePullbacks.lean) and [composition](../SharpLN/FrameComposition.lean) of controlled frame maps preserve polynomial differential systems. [Logarithmic derivatives](../SharpLN/LogValency.lean) are bounded by regular valency. On products of deep annular cores and small discs, [`Annular.Deep.of_counts`](../SharpLN/LogApproximationCosts.lean) uses periodicity on the log cover and Cauchy estimates to give the required integer slopes and accuracy. [Refinement into such products](../SharpLN/RefinementCosts.lean) has controlled cost and needs only ordinary one-dimensional counts. [`LN.Charts.of_graph`](../SharpLN/CellAtlas.lean) iterates the construction for every presentation satisfying `GraphBudget`. [`LN.Charts.graph_signs_of_ordinary`](../SharpLN/GraphSignCharts.lean) handles simultaneous graphs over one cell. The exponent is primitive recursive in the graph count and the original integer graph budget. Point fibers are allowed.

The [intrinsic cell estimate](../SharpLN/TupleMultiplicity.lean) removes point coordinates. It shifts the target inside the open intrinsic domain before covering the solution set with charts. Its polynomial bound counts isolated zeros with multiplicity for tests of multiple separately charged chains.

## Real product charts

For a real open box in a normalized counting product, [`Annular.Chain.sign_bound`](../SharpLN/MorseCounts.lean) gives at most $(D+2)^{(B+3)E(B)+1}$ components for an arbitrary Boolean combination of $D$ polynomial tests of degree at most $D$ in real outputs of degree at most $B$. The annular theorem supplies the uniform exponent $E$ for regular complex zeros at format $B$. Only the tested outputs have to be real on the box. The bound also applies to a covered set whose membership pulls back under a continuous parametrization to such tests.

- Group by the number of active tests. For each level, choose any finite sample of components and cut off the strict inequality by a [polynomial barrier](../SharpLN/MorseBox.lean) of degree $2n$ inside the box.
- Use [one regular perturbation](../SharpLN/RegularGradient.lean) for a sequence of scales tending to zero. [Persistence of minima](../SharpLN/MorseLevel.lean) forces a distinct critical point near each sampled component at one scale.
- [Frame-weighted gradient equations](../SharpLN/GradientBounds.lean) keep the same chain and cost at most $2D^2B + 2n + B$ in degree. At a solution the derivative of the weight is multiplied by zero. Real regularity gives complex regularity. This route does not require conservation of singular multiplicities.

## Exponential crossings

[`Presentation.graph_products_of_ordinary`](../SharpLN/OriginalTests.lean) handles independent graph blocks, unrestricted exponentials and free real coordinates. It counts components even after a continuous image and arbitrary polynomial sign constraints. The proof [removes one exponential](../SharpLN/ExpRemoval.lean) at a time. On a regular curve the first integral detects a crossing and a transverse determinant makes it locally one-to-one. Each component then contributes at most one crossing.

## From real graphs to all definable sets

The decisive step is [`Presentation.chart_strata`](../SharpLN/ChartGeometry.lean). It works with [products of generator charts](../SharpLN/ChartBlocks.lean) that include the chain states. The tangent equations can then be expressed using polynomial rows after clearing nonvanishing denominators. A [clean intersection argument](../SharpLN/CleanIntersection.lean) using a differential inequality gives local smooth models. [Constant ranks](../SharpLN/ContactRanks.lean) on a smooth decomposition control the relevant coordinate projections.

[Compact limits](../SharpLN/WallStrata.lean) and [ordered covers](../SharpLN/OrderedCover.lean) give compatible connected covers of compressed presentations. Components of box cuts are uniformly bounded, so [nullity passes to the limits](../SharpLN/NullLimits.lean). The intermediate covers may overlap. The [final refinement](../SharpLN/ArityDecomposition.lean) gives a disjoint partition into definable cells. Comparing pairs of walls controls the cost of each cell independently of the number of input sets.

[`effective_of_chart_strata`](../SharpLN/ChartCriterion.lean) combines the estimates. The [first-order comparison](../SharpLN/FirstOrder.lean) proves exhaustion. The [sharp rules](../SharpLN/SharpOperations.lean) and [original graph costs](../SharpLN/OriginalRegrading.lean) hold for the same filtration. [`sharp_ln_exp_original`](../SharpLN/MainTheorem.lean) has no cover, boundary, trajectory, or zero-count assumption.

## Scope

Primitive recursiveness concerns uniform **integer bounds** and the coefficient lists of the bounding polynomials. The theorem does not supply an algorithm for deciding predicates about unknown real coefficients or effective access to geometric witnesses.

This is an AI-assisted proof. Kernel verification applies to the Lean statements. The comparison to the mathematical sources and the choice of definitions still merit independent review.

## Reproduce the checks

Use the repository's [Lean toolchain](../lean-toolchain) and [pinned dependencies](../lake-manifest.json). Run from the repository root.

```sh
lake exe cache get
lake build SharpLN
lake env lean -DwarningAsError=true SharpLNAudit.lean
```

The default build includes SharpLN. `Audit.lean` checks the Dulac project.
`SharpLNAudit.lean` restates representative results, requires every source
module under `SharpLN/` to be imported, and checks all declarations in the
private environment and their transitive dependencies. The only permitted
axioms are `propext`, `Classical.choice` and `Quot.sound`. Assumptions
of implications appear in the theorem types. See the
[supplement](Extensions.md) for the later Pfaffian and period results.

The [export list](sharp-ln-targets.txt) contains both unconditional and conditional results. To replay these and their dependencies with the Lean kernel, use a POSIX shell.

```sh
lake env leanexport SharpLN -- $(cat docs/sharp-ln-targets.txt) > .lake/sharp-ln.ndjson
lake env leanchecker --from-export .lake/sharp-ln.ndjson
```

The Lean sources at `bda2401214011cf6def28533bb924f0e08e007f4` passed these checks with Lean 4.35.0. The audit visited 12,068 project declarations in 602 modules and 75,574 declarations including dependencies. The default Lean kernel accepted the 110 exported targets and their dependencies. The local export was 599,221,645 bytes with SHA-256 `488940bfdf7017849248f49398d83d537bdbdc9d6eb1a73917977e4989732013`. This digest identifies the checked run. Export order and line endings can affect the file digest.

## Sources

- G. Binyamini, [*Log-Noetherian functions*](https://arxiv.org/abs/2405.16963v1), especially §§1.9, 2 and 6, for the LN formats and the conjecture. See also Proposition 13 for variation of argument and [*Multiplicity estimates: a Morse-theoretic approach*](https://arxiv.org/abs/1406.1858v2) for the trajectory estimate used in the manuscript.
- G. Binyamini, D. Novikov and B. Zak, [*Sharply o-minimal structures and sharp cellular decomposition*](https://arxiv.org/abs/2209.10972v2), for the sharp rules and the presentation arguments in §§5.2–5.3.
- S. Basu, R. Pollack and M.-F. Roy, [*An asymptotically tight bound on the number of semi-algebraically connected components of realizable sign conditions*](https://arxiv.org/abs/math/0603256), for stronger classical sign-condition estimates. The elementary deformation above is included to prove a sufficient polynomial estimate directly in Lean.
- The projection and lifting of polynomial sign tests follows classical cylindrical algebraic decomposition. See S. Basu, R. Pollack and M.-F. Roy, *Algorithms in Real Algebraic Geometry*, second edition, chapter 11. The implementation uses Gram determinants to test rank.
- See the [manuscript](../papers/sharp-ln/paper.tex) for the precursors of the compact-limit and Pfaffian methods, and the repository [credits](../CREDITS.md) for Mathlib and the origin of the audit script.
