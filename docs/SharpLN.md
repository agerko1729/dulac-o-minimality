# Lean status of the log-Noetherian exponential theorem

**Theorem 1.2 is open in Lean.** The [manuscript](../papers/sharp-ln/paper.pdf) proposes a proof. The [current reduction](../SharpLN/LNExpReduction.lean) has two outstanding geometric inputs, the higher-dimensional fiber bound and a bound for compatible covers of compact presentations. It does not verify Binyamini's Conjecture 4 or use the Pfaffian format in (147)–(148).

[Lean entry point](../SharpLN.lean) · [Statement and axiom checks](../SharpLNAudit.lean) · [Manuscript source](../papers/sharp-ln/paper.tex) · [Manuscript review](../papers/sharp-ln/REVIEW.md)

## What to check first

All names below are in the namespace `SharpLN`. In the fiber problem $m,q$ are the two ambient dimensions, $k$ is the dimension of the piece and $D$ bounds both the number and the degrees of real polynomial sign tests.

| Manuscript statement | Lean result | Status |
|---|---|---|
| Lemma 2.1, $k=0$ | [`FiberDescent.Presentation.zero_bound`](../SharpLN/PolyIsolated.lean) | Proved, including the cardinality bound for the piece |
| Lemma 2.1, $k=1$ | [`FiberDescent.Presentation.one_bound`](../SharpLN/PolyCurveFibers.lean) | Proved for all $m,q$ and all fibers when $\eta<b$ |
| Lemma 2.1, almost all fibers | [`Sheets.top_count`](../SharpLN/FiniteArea.lean) | Finiteness and a locally integrable counting density in every dimension when $\eta<b$ |
| Lemma 2.1, all fibers | [`FiberDescent.of_test_boundaries`](../SharpLN/TestBoundary.lean) | Conditional on test-function boundary identities and cone data of controlled complexity |
| §2.1, quantitative real semialgebraic geometry | [`Delineation.eliminate`](../SharpLN/Elimination.lean), [`barrier_cover`](../SharpLN/PolynomialPatches.lean) | Proved one-variable elimination and disjoint sign-invariant smooth patches with polynomial barriers |
| §3, ordinary polydiscs | [`ordinary_of_fibers`](../SharpLN/LNExpReduction.lean) | Conditional only on `FactoredFiberBound` |
| Theorem 4.1, polynomial tests of $z_j$ and $a_j/z_j$ | [`ComplexPolynomial.annular_bound`](../SharpLN/ComplexPolynomialAnnular.lean) | Proved for distinct ambient-isolated common zeros, including singular ones |
| Theorem 4.1, one reciprocal coordinate | [`RationalZeros.reciprocal_annulus`](../SharpLN/RationalZeros.lean) | Proved with analytic multiplicities |
| Theorem 4.1, transfer to arbitrary annuli | [`Annular.curveReduction`, `regular_zeros_of_ordinary`](../SharpLN/AnnularTheorem.lean) | Transfer proved. The regular-zero bound requires only the ordinary polydisc estimate from §3 |
| §6, real Boolean tests on product charts | [`Annular.signs_of_ordinary`](../SharpLN/ChartBounds.lean) | Conditional only on the ordinary regular-zero estimate, with primitive recursive exponent |
| §5, approximation of logarithmic radii | [`Annular.Deep.of_counts`](../SharpLN/LogApproximationCosts.lean) | Conditional on the one-dimensional ordinary count and the specified margins |
| §§5–6, variable cells and exponential graphs | [`Presentation.graph_products_of_ordinary`](../SharpLN/OriginalTests.lean) | Conditional only on the ordinary estimate, in the stated integer graph budgets |
| Theorem 1.2, all sets and cells | [`effective_of_fibers_and_covers`](../SharpLN/LNExpReduction.lean) | Conditional on `FactoredFiberBound` and `CoverBounds` with monotone primitive recursive costs |

## What the target says

[`Filtration.EffectiveLNExp`](../SharpLN/Regrading.lean) is a **proposition**. Its witnesses would give one exhaustive filtration and monotone primitive recursive integer functions $E,U$ before any choices of domains or formulas. The LN graph cost would be $(\max(2,k,a),1)$ for graph arity $a$ and presentation budget $k$. The unrestricted exponential graph would cost $(2,1)$. In every dimension the number of connected components would be at most $(D+2)^{E(F)}$. A cylindrical decomposition compatible with $N\ge1$ sets would have at most $(N+D+2)^{E(F)}$ cells. The cost bound $(U(F),(D+2)^{E(F)})$ for each cell is independent of $N$.

- [`LN.GraphBudget`](../SharpLN/LogNoetherian.lean) counts the extended cell, chain, output polynomial and inverse extension gap. It uses integer presentation bounds, ambient analytic representatives, ordered radii on the extended base and the exact real domain. Ordinary discs contain both real signs. Punctured discs and annuli use the positive real part. No reciprocal inner radius or bound on modulus occurs in this definition.
- [`Filtration.Cost`](../SharpLN/Filtration.lean) is the inductive closure under the sharp operations. [`Formula.definable_iff_formula`](../SharpLN/FormulaLanguage.lean) identifies the sets so generated with formulas in the explicit polynomial and graph syntax. [`Model.definable_iff`](../SharpLN/FirstOrder.lean) also identifies this closure with first-order definability with parameters in Mathlib's language of ordered real rings expanded by the specified graph relations. The smaller target `Filtration.LNExpBound` asks only for component counts for this generated family.
- [`Filtration.CellBounds`](../SharpLN/Cells.lean) requires a partition of the whole space by connected cells with definable continuous finite walls. Initial-coordinate projections of cells are equal or disjoint in every dimension.
- [`Presentation.cost_layer`](../SharpLN/PresentationDepth.lean) bounds the number of layers by $4F+1$ after grouping Boolean operations. [`Presentation.LocalBounds`](../SharpLN/PresentationCosts.lean) specifies the required estimates for one Boolean block or coordinate operation. [`Presentation.of_presentations`](../SharpLN/SharpClosure.lean) takes the sharp closure and transfers cell estimates. [`Filtration.regrade_of_decomposition`](../SharpLN/Regrading.lean) lowers the exponential graph's format from three to two. The shifted filtration can be larger than the least such extension.

From `LNExpBound`, [`Model.o_minimal`](../SharpLN/FirstOrder.lean) proves that every definable subset of the line is a finite union of points and intervals. [`Unary.sharp_cells`](../SharpLN/UnaryCells.lean) gives a compatible partition of the line. For $N$ sets with at most $M$ components apiece, at most $8NM+1$ cells suffice, with cost $(2,6)$ per cell.

## Lemma 2.1

The [input](../SharpLN/SemialgebraicFibers.lean) is a locally closed set with smooth embedded tangent charts, a compact container, $dH=AB$, an operator error bound on $A-I$, and the stated rank and angle conditions. The projection $L$ only needs to be a contraction. The piece, container and graph of $B$ have sign budgets. $H$ need not have a sign budget.

1. [Pure-power equations](../SharpLN/PolyGrid.lean) $x_i^N=Q_i(x)$ with $\deg Q_i<N$ have at most $N^m$ solutions. Polynomial evaluation on any finite sample is onto by interpolation and factors through a span of at most $N^m$ monomials.
2. Adding $t\sum x_i^{N+1}$ gives such a system at every local minimum. [Persistence on small balls](../SharpLN/StrictMinima.lean) proves the bound $(D+2)^m$ for [strict local minima](../SharpLN/PolyMinima.lean) of any degree-$D$ polynomial.
3. For sign tests $p_i$, group points by the number $r$ of tests that are nonzero. This level is $e_{r+1}=0,\ e_r>0$ for the elementary symmetric functions of the $p_i^2$. Signs are locally constant there. [Separation of compact components](../SharpLN/CompactSeparation.lean) and a [deformation of orders $t$ and $t^2$](../SharpLN/LevelMinima.lean) bound the number of components of each level. Summing yields [$(D+1)(2D^2+3)^m\le(D+2)^{3m+1}$](../SharpLN/PolyLevels.lean) for **any** Boolean sign condition. This also controls [continuous images and isolated incidence points](../SharpLN/PolyIncidence.lean).
4. For $k=0$ the charts isolate each point. For $k=1$ local invertibility and the [topology of maps to the line](../SharpLN/ExpCrossingTop.lean) give at most one preimage per connected component. Both fiber bounds are $(D+2)^{3m+1}$.
5. For higher $k$, the [direction construction](../SharpLN/FlagDirections.lean) uses signed coordinate displacements. The [angle losses](../SharpLN/FlagThreshold.lean) have primitive recursive denominators. [Orientation](../SharpLN/Orientation.lean), [signed incidence cancellation](../SharpLN/Flags.lean), the [almost-everywhere density identity](../SharpLN/Densities.lean) and [persistence of samples under open maps](../SharpLN/Fibers.lean) give a bound independent of the angle once the boundary data exist.
6. [Countably many disjoint inverse charts](../SharpLN/Atlas.lean) give a change-of-variables formula. A [coordinate minor comparison](../SharpLN/CoordinateMinors.lean) and a [bound on overlap](../SharpLN/ProjectedSheets.lean) from isolated polynomial incidences show that the total area is [finite](../SharpLN/FiniteArea.lean). This gives exact counting almost everywhere in every dimension. The area bound itself need not be uniform.
7. For [test functions](../SharpLN/TestBoundary.lean), a [signed integral estimate](../SharpLN/SignedArea.lean) bounds each terminal cone contribution using the induction hypothesis. [Charts on open sides](../SharpLN/ConeCharts.lean) and [rank-deficient contributions](../SharpLN/ConeRank.lean) give ways to construct those terms. A nonnegative bump function detects any finite sample of an exceptional fiber by openness of the map.

**Missing for $k\ge2$.** `HigherTestBoundaries` requires a stratified incidence matrix with square zero, a product boundary identity for smooth compactly supported tests, and a representation of every terminal contribution by zero or by a signed cone integral over a lower-dimensional admissible piece. Its complexity score must be polynomial in $D$ with a primitive recursive exponent. The reduction assumes neither finiteness nor a counting estimate for the top map. The stratification with the frontier condition and the Stokes identity for arbitrary admissible pieces remain unproved. [`BoundaryData`](../SharpLN/FiberDescent.lean) also supports a separate reduction phrased directly in terms of densities.

For the algebraic part of the stratification, [`Delineation.survey`](../SharpLN/RootBudget.lean) uses at most $2(d+1)$ tests of degree at most $4(d+1)L$ for a degree-$d$ univariate polynomial with coefficient polynomials of degree at most $L$. Their vanishing pattern detects nullification, degree drops and the number of distinct complex roots. The [Gram determinant](../SharpLN/RootMatrix.lean) tests whether $p$ divides $qp'$ for a nonzero polynomial $q$ of degree less than a specified threshold. [Persistence](../SharpLN/RootPersistence.lean) follows from the product formula without assuming simple roots. [Pairwise products](../SharpLN/RootCoincidence.lean) preserve root coincidences. [Thom's lemma](../SharpLN/Thom.lean) and the [one-sided sign rule](../SharpLN/SideSigns.lean) give a [connected lifting step](../SharpLN/SignTower.lean). This proves two quantitative statements.

- [Projection](../SharpLN/Elimination.lean) of a sign condition of cost $D$ from $n+1$ real variables to $n$ variables has cost at most $(D+2)^{10^{n+1}}$.
- [Smooth decomposition](../SharpLN/PolynomialPatches.lean) in $n$ variables uses at most $(D+2)^{(10^n+2)(3n+1)}$ disjoint connected sign-invariant pieces. The same bound holds for their costs. Each piece is locally the full zero set of a fixed polynomial tuple with independent differentials. A [polynomial barrier](../SharpLN/RegionBarrier.lean) is positive on it and vanishes on its frontier in its closure. No regularity of the original zero loci is assumed.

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

**Missing for the unconditional theorem.** The ordinary estimate in §3 remains open. The deduction for general singular isolated zeros with intersection multiplicities is also open. The real component argument below uses only regular complex zeros.

## Original LN format

[Constant-modulus normalization](../SharpLN/ConstantProduct.lean) applies when there are no point fibers and each radius has constant absolute value on the enlarged base. It preserves the individual graph budget. Given $m>0$ graphs on the same such cell with a common extension and budget $k$, [`LN.real_graph_counts`](../SharpLN/GraphProducts.lean) transfers a finite sample of regular real zeros of a square system of degree $d$ to a normalized system of format $(m+1)k$ and degree $dk$. A primitive recursive exponent $E(B)$ for normalized counts would thus give the exponent $(k+1)E((m+1)k)$ in the original test degree. No bound on the ratios of radii enters.

For variable radii, [`Walls.Approximation.charts`](../SharpLN/VariableProducts.lean) constructs buffered Laurent monomial charts from affine approximations of the logarithms of the radii. [Pullback](../SharpLN/FramePullbacks.lean) and [composition](../SharpLN/FrameComposition.lean) of controlled frame maps preserve polynomial differential systems. [Logarithmic derivatives](../SharpLN/LogValency.lean) are bounded by regular valency. On products of deep annular cores and small discs, [`Annular.Deep.of_counts`](../SharpLN/LogApproximationCosts.lean) uses periodicity on the log cover and Cauchy estimates to give the required integer slopes and accuracy. [Refinement into such products](../SharpLN/RefinementCosts.lean) has controlled cost and needs only ordinary one-dimensional counts. [`LN.Charts.of_graph`](../SharpLN/CellAtlas.lean) iterates the construction for every presentation satisfying `GraphBudget`. [`LN.Charts.graph_signs_of_ordinary`](../SharpLN/GraphSignCharts.lean) handles simultaneous graphs over one cell. The exponent is primitive recursive in the graph count and the original integer graph budget. Point fibers are allowed. The model of original presentations is discussed below.

## Real product charts

For a real open box in a normalized counting product, [`Annular.Chain.sign_bound`](../SharpLN/MorseCounts.lean) gives at most $(D+2)^{(B+3)E(B)+1}$ components for an arbitrary Boolean combination of $D$ polynomial tests of degree at most $D$ in real outputs of degree at most $B$. The hypothesis is a uniform exponent $E$ for regular complex zeros at format $B$. Only the tested outputs have to be real on the box. The bound also applies to a covered set whose membership pulls back under a continuous parametrization to such tests.

- Group by the number of active tests. For each level, choose any finite sample of components and cut off the strict inequality by a [polynomial barrier](../SharpLN/MorseBox.lean) of degree $2n$ inside the box.
- Use [one regular perturbation](../SharpLN/RegularGradient.lean) for a sequence of scales tending to zero. [Persistence of minima](../SharpLN/MorseLevel.lean) forces a distinct critical point near each sampled component at one scale.
- [Frame-weighted gradient equations](../SharpLN/GradientBounds.lean) keep the same chain and cost at most $2D^2B + 2n + B$ in degree. At a solution the derivative of the weight is multiplied by zero. Real regularity gives complex regularity. This route does not require conservation of singular multiplicities.

## Exponential crossings

[On any interval avoiding zero](../SharpLN/ExpSigns.lean), an arbitrary Boolean sign test of $N$ polynomials of degree at most $d$ in $(x,a_i/x,\exp x)$ has at most $2N(d+1)(2d+1)+1$ connected components. This includes unbounded intervals and identically vanishing tests. For transverse crossings on curves, [the first integral](../SharpLN/ExpCrossing.lean) $y\,e^{-x}$ gives uniqueness on each connected component. The [descent with several graph conditions](../SharpLN/ExpCrossingBounds.lean) requires geometric selection and compact exhaustion bounds.

[`Presentation.graph_products_of_ordinary`](../SharpLN/OriginalTests.lean) handles independent graph blocks, unrestricted exponentials and free real coordinates. It counts components even after a continuous image and arbitrary polynomial sign constraints. The proof [removes one exponential](../SharpLN/ExpRemoval.lean) at a time. On a regular curve the first integral detects a crossing and a transverse determinant makes it locally one-to-one. Each component then contributes at most one crossing. This bypasses the geometric selection assumptions of the earlier curve reduction.

## From real graphs to all definable sets

[`effective_of_fibers_and_covers`](../SharpLN/LNExpReduction.lean) concludes `EffectiveLNExp` from the factored fiber bound and `CoverBounds (sources MarginBlocks) compress U V` with monotone primitive recursive $U,V$.

1. [`margin_sources_of_ordinary`](../SharpLN/ExponentialBoxes.lean) bounds components of compact polynomial sign constraints on independent graph blocks. Each LN block adds a positive coordinate bounded by all the real fiber margins. The exponential block is unrestricted. This proof uses the ordinary bound. The source estimate is [unconditional in total ambient arity at most two](../SharpLN/SmallSources.lean). This arity includes the margin and graph coordinates, so the special case permits only zero-input LN functions.
2. [`CoverBounds`](../SharpLN/CoverCriterion.lean) asks for compatible preconnected covers of the compressed sets with controlled base projections. The proof uses [compact limits](../SharpLN/CompactExhaustion.lean) and the [coordinate compression](../SharpLN/CompressGraph.lean). This estimate in arbitrary dimension remains open. [Nullity passes to compact limits](../SharpLN/NullLimits.lean) under uniform component bounds for box cuts.
3. [`effective_of_margin_covers`](../SharpLN/MarginDecomposition.lean) constructs individually controlled definable walls and cylindrical cells by induction on arity. The [ordering argument](../SharpLN/SharpWalls.lean) uses tests on pairs of inputs while keeping the cost of any single wall independent of the family size. [Refinement](../SharpLN/VerticalBounds.lean) aligns initial projections. A separate vertical decomposition hypothesis is unnecessary in this reduction.

## Scope of the translation

- The [integer presentation model](../SharpLN/LogNoetherian.lean) uses ambient analytic representatives on enlarged complex cells. It combines the chain and polynomial contributions before rounding the function cost. The library handles point fibers in this model. It does not formalize a separate theory of intrinsic holomorphic functions on arbitrary lower-dimensional complex cells or prove the equivalence of every convention for their representatives.
- The quantitative results concern the displayed budget. Real parameters and test coefficients are arbitrary. Primitive recursiveness pertains to the integer upper bounds, without an oracle or a proposed algorithm for deciding signs of real parameters.
- The estimates for the full structure remain conditional. The manuscript's claim counting singular complex zeros with their intersection multiplicities is outside the regular-zero argument used for the real theorem.

## Reproduce the checks

Use the repository's [Lean toolchain](../lean-toolchain) and [pinned dependencies](../lake-manifest.json). Run from the repository root.

```sh
lake exe cache get
lake build SharpLN
lake env lean -DwarningAsError=true SharpLNAudit.lean
```

The existing default build and `Audit.lean` check the separate Dulac project. `SharpLNAudit.lean` restates representative results, requires every source module under `SharpLN/` to be imported, and checks all declarations in the private environment and their transitive dependencies. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. Assumptions of implications appear in the theorem types. An axiom check cannot discharge them.

The [export list](sharp-ln-targets.txt) contains both unconditional and conditional results. To replay these and their dependencies with the Lean kernel, use a POSIX shell.

```sh
lake env leanexport SharpLN -- $(cat docs/sharp-ln-targets.txt) > .lake/sharp-ln.ndjson
lake env leanchecker --from-export .lake/sharp-ln.ndjson
```

## Sources

- G. Binyamini, [*Log-Noetherian functions*](https://arxiv.org/abs/2405.16963v1), especially §§1.9, 2 and 6, for the LN formats and the conjecture. See also Proposition 13 for variation of argument and [*Multiplicity estimates: a Morse-theoretic approach*](https://arxiv.org/abs/1406.1858v2) for the trajectory estimate used in the manuscript.
- G. Binyamini, D. Novikov and B. Zak, [*Sharply o-minimal structures and sharp cellular decomposition*](https://arxiv.org/abs/2209.10972v2), for the sharp rules and the presentation arguments in §§5.2–5.3.
- S. Basu, R. Pollack and M.-F. Roy, [*An asymptotically tight bound on the number of semi-algebraically connected components of realizable sign conditions*](https://arxiv.org/abs/math/0603256), for stronger classical sign-condition estimates. The elementary deformation above is included to prove a sufficient polynomial estimate directly in Lean.
- The projection and lifting of polynomial sign tests follows classical cylindrical algebraic decomposition. See S. Basu, R. Pollack and M.-F. Roy, *Algorithms in Real Algebraic Geometry*, second edition, chapter 11. The implementation uses Gram determinants to test rank.
- See the [manuscript](../papers/sharp-ln/paper.tex) for the precursors of the compact-limit and Pfaffian methods, and the repository [credits](../CREDITS.md) for Mathlib and the origin of the audit script.

The Lean development is AI-assisted. Its verification applies to the formal statements under their displayed assumptions.
