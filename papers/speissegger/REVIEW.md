# Referee review

[Manuscript](speissegger-arxiv.pdf) · [Lean sources](anc/README.txt) · [Verification record](verification.txt)


## Which conjectures survive scrutiny?

> The revised paper supports the two conjectures stated in the March 2022 lectures under the endpoint-germ interpretation. It supports only a specified local version of the 2018 proposal. An unrestricted first-hit claim would be false.

This is an AI-assisted adversarial review. Separate readings examined the analysis, the geometry, the prior literature and the match to the revised Lean statements. Independent human refereeing remains outstanding.

### Theorem A(i) · Sphere

The [March 14 construction](https://math.mcmaster.ca/~speisseg/blog/?p=14251) and [March 16 conjecture](https://math.mcmaster.ca/~speisseg/blog/?p=14380) use regular progress through cells. The geometric relation has its full natural domain. The scalar assertion uses short germs in independent coordinates analytic at the limiting ends. One structure works for all analytic tangent fields.

### Theorem A(ii) · Germs

The [March 21 conjecture](https://math.mcmaster.ca/~speisseg/blog/?p=14452) concerns almost regular germs. One representative per germ is chosen before any formula. The same expansion admits all these graphs, the endpoint maps and arbitrary first-order quantification over real variables.

### Theorem B · Equations

One definable relation gives the graph of the maximal solution for each parameter and initial point. The right side is globally subanalytic and continuously differentiable in each open phase fibre. No continuity in the parameter is required.

### Theorem C(i) · Passages

The [2018 proposal](https://arxiv.org/pdf/1804.03585#page=9) leaves the general limit case unspecified. The theorem gives partial transitions near a prescribed oriented path with regular ends and unrestricted first returns to connected sections. The path is fixed before varying the coefficients.

### Theorem C(ii) · Cycle detection

For each degree, finitely many families of sections meet every cycle. The section sets are jointly semialgebraic. Their return maps are definable in the larger expansion. Isolation detects cycles even with the whole arc restricted to an open set.

### What is still open here

No canonical transitions at arbitrary singular continua are supplied. Equality of the expansion in the paper with the one used by Lean is unresolved. Neither the field degree nor the space of all paths is a definable parameter.

## Objections and corrections

### A false assertion about regular transport

The previous §9 asserted that a regular reference path can be covered by neighbourhoods that remain regular in nearby fibres. The hypotheses require joint continuity only near the ends.

> Take the horizontal path from (0, 0) to (1, 0). At parameter zero use the field (1, 0). At every other parameter use the field (1 − χ(x), 0), where

χ(x) = max(0, 1 − (4x − 2)²)².

The family is semialgebraic, continuously differentiable in each fibre and unchanged near both ends. The midpoint becomes an equilibrium.

Section 9 now requires joint continuity and a common domain along the transport for this shortcut. Its general proof already permits interior discs containing equilibria. Theorem C(i) keeps its stated hypotheses.

### Hypotheses behind joint definability

**Disconnected frontier.** An infinite strip can have two boundary components. Section 10 takes the frontier on the one-point compactification of the plane and keeps the field and both regular ends on the punctured sphere. This construction is distinct from homogenization.

**Larger language.** A restriction definable using the new germs need not be available in the earlier Dulac expansion. Section 10 now uses the unrestricted directed monotone relation. For related ends A and B, a point Z distinct from them is interior exactly when A reaches Z and Z reaches B in that relation. One may impose the restriction afterwards.

**Scalar charts.** Section 6.3 now requires the charts themselves to vary definably in a joint claim. Rescaling the inlet of horizontal transport by an arbitrary parameter-dependent factor could otherwise encode a nondefinable set.

### Three attempts to strengthen the statements fail

**Full scalar intervals.** An analytic reparametrization at the inlet can oscillate near an excluded far end. The example in §6.3 has infinitely many isolated crossings with the identity.

**Product domains.** The square polycycle in §9 loses some arbitrarily short passages in every neighbourhood of the coefficients.

**Extra circuits.** Both cubic examples of §10.2 give nondefinable joint first hits in shrinking spatial tubes. Strict oriented path matching avoids this obstruction. A first hit also excludes every intermediate target visit.

## What the new Lean terms prove

> `Methods.verified` has type `Methods.Claims`. In `Methods.Common` the germ radii and relation symbols used by the earlier theorem are also the witnesses for the stronger polynomial section result.

### Puiseux reduction in a fixed analytic rectangle

`Puiseux.Arithmetic` includes analytic ramification and Euler differentiation. `Puiseux.Steps` proves strict descent for the denominator. For a differentiated state of order d with outside exponent ν, it proves that 2d plus the indicator of ν < 0 strictly decreases. Order alone fails in the exceptional quadratic case in §5.3.

`Puiseux.Reduction` covers both comparable and separated distances. The input numerator includes the derivative of the physical abscissa with respect to log h. After the shear a resonance is excluded. The region identities must hold throughout a window. An individual stationary solution cannot justify equating states on that window.

`Puiseux.fixed_partition` supplies finite written rules. `Puiseux.fixed` recovers the exact equation in the common expansion. `Puiseux.standalone` gives a separate existential o-minimal theorem. Its dependency test excludes the two general field reductions. The earlier sphere and family proofs still occur in the simultaneous result.

### Stratification of the sphere

`Strata.verified` constructs a finite partition over the single velocity graph. It proves the frontier condition on both surfaces, component signs, regular gates, coverage and agreement of the leaf and progression tests. Uniform choice in families and the definite outgoing cell at each gate are deductions in §6.3 beyond this fixed-field statement.

### Polynomial sections on the full surface

`AlgebraicSections.Polynomial` requires ordered-field formulas in the coefficients and section points. Tarski–Seidenberg gives the equivalence with semialgebraicity outside Lean. The proof ranks transverse jet heights and adds straight transversals at exceptions. A second pole can avoid the orbit and the compact section arc. No chart pole is deleted from the return or isolation tests.

### An intermediate difference for Theorem B

The text constructs joint local equations. The Lean partitions allow index-dependent auxiliary values and recover the full joint maximal-solution relation. The intermediate labels need no definable selection.

## Attribution and novelty

### Finiteness and first returns

The finiteness theorem for a single planar polynomial field is due independently to Écalle and Ilyashenko. [OpenAI’s manuscript](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/uniform-bounds-for-planar-polynomial-limit-cycles-September-24-2026/uniform-bounds-for-planar-polynomial-limit-cycles-September-24-2026.pdf) treats degree-uniform finiteness. The [Hilbert16 exposition](https://hexagonmath.org/2612.02523v1) contributed by A. Gerko supplies isolated-zero results, a counting principle and five endpoint models. Exclusion of the final degree bounds leaves those major inputs in use.

The [Dulac preprint](https://github.com/agerko1729/o-minimality/blob/add2524669959257b82388c5a0e7d5694039099f/paper/paper.pdf) answers [questions of Dmitry Novikov](https://github.com/agerko1729/o-minimality/blob/add2524669959257b82388c5a0e7d5694039099f/CREDITS.md). It already unifies individual analytic saddle and saddle-node transitions and proves joint polynomial passages, connected-section returns and isolation. Its Theorem 8.1 allows polynomial first hits in certain simply connected domains. The [Paris](https://gtm.imj-prg.fr/Speissegger-10.pdf#page=7) and [Vienna](https://kgrc.univie.ac.at/eventsnews/event-details/how-can-model-theory-help-understand-hilberts-16th-problem) polynomial return questions already follow from that work.

### What is added for trajectories

The common expansion now covers arbitrary analytic fields on the sphere, including nonisolated zeros, and jointly treats maximal solutions with globally subanalytic data. The local analytic saddle result addresses the [varying-ratio problem](https://www.birs.ca/workshops/2020/20w5204/files/Speissegger.pdf#page=61). [Kaiser, Rolin and Speissegger](https://arxiv.org/abs/math/0612745) already treated an analytic unfolding with fixed nonresonant ratios.

The cycle bound for each compact analytic family requires no genericity. [Gulkanov’s Hilbert–Arnold result](https://arxiv.org/abs/2612.11525) concerns neighbourhoods of an open dense class of smooth families. The paper claims neither such neighbourhood stability nor an effective bound.

### What is added for germs

A version of the germ conjecture appears in [Speissegger, §7](https://arxiv.org/pdf/1606.02751#page=26). His Hardy field already contains the almost regular germs in logarithmic coordinates. [Galal, Kaiser and Speissegger](https://arxiv.org/pdf/1806.01732#page=2) include also the unary germs of the restricted analytic exponential field. The 2022 lectures restate the question.

Relevant o-minimal precedents include the constant-coefficient case of [Kaiser, Rolin and Speissegger](https://arxiv.org/abs/math/0612745), the multisums of [Rolin, Servi and Speissegger](https://arxiv.org/abs/2203.15047), and [Seo’s seminar announcement](https://math.mcmaster.ca/events/model-theory-seminar-ilgwon-seo/). The paper now distinguishes these results and states what it uses from Wilkie’s criterion, Chernikov’s proof and Kirov’s Jordan theorem formalization.

> Divergence already occurs for nonresonant saddle maps, as [Mirabi](https://arxiv.org/abs/2609.13189) illustrates. The new result allows unbounded polynomial degrees and exponents of infinite rational rank. Quantified formulas may mix these germs with trajectory endpoints in one expansion.

## Verification and residual risk

> All six checker modes accepted the same proof bytes. Literal theorem types matched the separately rebuilt definitions. Mechanical replay addresses the proof terms. Interpretation of the original conjectures and translation to mathematical prose remain subject to review.

### What was rebuilt

The archived project contains 544 source files and records. The build reused 502 compiled original modules and the pinned dependencies. It compiled 157 ancillary modules with warnings treated as errors. The isolated statement build used Mathlib and rebuilt 23 ancillary modules without the research libraries.

The entire statement export was identical to the beginning of the proof export. Lake compared 39 literal closed types and traversed the axioms of 105 targets. Only `propext`, `Classical.choice` and `Quot.sound` were admitted. A separate exclusion test covered the initial Puiseux block.

### Adversarial tests of statement identity

Lake accepted the six original definitions and rejected each modified definition with the same name. The changes removed the pure-field requirement, weakened strict descent, dropped spherical frontier incidence, excluded a chart pole, weakened the square inlet quantifier and permitted earlier visits to the cubic target.

### How to reproduce the checks

Nanoda initially ran out of memory. It accepted the same proof on a retry with one worker. All other Nanoda settings were unchanged.

See `anc/README.txt` for the pinned revisions. The replay modes are leanchecker, lean4lean, con-ron with verification, nanoda_bin, leanchecker-paranoid and con-leche. Some share code. The first proof export and the clean compilation produced byte-identical exports.

The submission ZIP contains one TeX document and the ancillary sources. Offline pdfLaTeX and XeLaTeX builds give 42 pages with a blank byline. The review and the verification record are separate from the submission archive.

**SHA-256 of the submission ZIP**

`93da072ac254fb264534c1818d7f61d604bdf9794e6f0e655f6f13362c744d5a`

**SHA-256 of the independent statement export**

`3e0d119c443e89ea9e93e9e00c82caea902a840eb20e55a6c1f40840760fbe50`

**SHA-256 of the combined proof export**

`54cfcf6be4312bb336a5854343d37f0011ff0500750ddc6c52b38350823d5d2e`
