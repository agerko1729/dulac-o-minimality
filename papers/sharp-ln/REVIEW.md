# Adversarial review of the LN manuscript

[Paper](paper.pdf) · [Source](paper.tex) · [Run the examples](README.md#rebuild-and-run-the-examples)

**18 December 2026.** This is an AI-assisted internal review. After the revisions below, the review found no counterexample to the stated theorems under their stated hypotheses. Independent mathematical review and formal verification are outstanding. The checks below test examples and selected estimates. They leave the general proof open to scrutiny.

## Verdict on scope

**Theorem 1.2 stands on a separate argument.** The proposed bounds for the unrestricted exponential over the LN base do not depend on (147)–(148). Sections 2–5 give the analytic estimates. Sections 6–9 and 11.1 turn them into sharp bounds on the original LN graphs. The proof on page 3 then uses the rule $f'=f$ and the same graph criterion. It needs neither the scalar iteration of §10 nor the branch selection of §11.3.

**[Conjecture 4](https://arxiv.org/pdf/2405.16963v1#page=8) asks for a sharp filtration.** Theorem 1.1 proposes one for the unrestricted analytic generators with LN-definable triangular rules and an LN-definable output map. The [printed definition](https://arxiv.org/pdf/2405.16963v1#page=34) displays prefixes in (146), describes coefficients on the full image and leaves the restriction domain in (147) unspecified. The manuscript identifies the reading it uses. It makes no claim for arbitrary coupled systems or arbitrary nondefinable outputs.

**Assigning costs from (147)–(148) is a further claim.** Fix one family of presentations and one primitive-recursive bound for the family. The direct route needs controlled descriptions of the domain, rules on attained prefixes and output. A second route uses counted analytic extensions on open sets about the full solution graph, locally independent of later states. It constructs rules in earlier scalar extensions. It need not produce prefix rules in the original base. A bound for (147) alone cannot use an image description paid for only in (148).

## What changed

- The opening theorem names the base, separates existence from the numerical comparison and states the quantifiers on the common bound. Section 11.2 includes the domain in the conversion and specifies where finite original derivations are required.
- The end of §11.3 gives a new obstruction. A constant chain over a cell with a polynomial upper wall produces $m+1$ intervals in a single horizontal slice. The derivative and output maps are fixed. Omitting the domain cost would give a false uniform bound.
- Section 2.1 derives constancy of the signed multiplicity even where the support might miss part of a face. It explains why critical points contribute nothing in the incidence bound. An interval illustrates the signs in Lemma 2.1.
- Lemma 7.1 now records that selecting components preserves the pair $(F,D)$ and that imposing a new constraint uses its costs. The proof keeps the selected terms along a single subsequence.
- Section 1.4 and citations at the relevant steps distinguish antecedents from proposed refinements. The guide on page 2 links to the estimates and the limitations.

## Where a refutation would matter most

| Place | Failure tested | Safeguard in the argument |
| --- | --- | --- |
| Lemma 2.1 and Theorem 3.1 | Tiny nonzero Jacobians or vector fields that commute only along the solution could defeat a uniform fiber bound. | A separate projection direction is chosen on each face. Flags through rank-deficient faces survive. Vanishing of finitely many trajectory derivatives forces the brackets to vanish along the path. |
| Theorem 4.1 | One chart per radial scale grows with the modulus. Omitting an inner lateral boundary can lose a zero. | Area in the coordinates $(z_j,a_j/z_j)$ controls both ends. The proof groups strips by area, excludes every lateral wall and counts the remaining windings. Each recursive call lowers $(n+1)2^s$. |
| Theorem 5.1 and §11.1 | Tiny variable radii or a small extension parameter could introduce uncharged reciprocals. | The unscaled radii stay ordered on the extended base. Product charts use integral exponents and pull back the extended radii. Compensating scalar factors enter polynomial tests. |
| Theorems 6.1 and 6.4, §§7–9 | A singular rule can destroy clean intersection. A compact limit can lose definability. A long list of heights could increase format. | The direct argument uses locally Lipschitz rules. Compact limits first give topological partitions. After ordinary o-minimality is established, §9.3 constructs definable cells and compares inputs in pairs. Individual cell degree is independent of the number of inputs. |
| Theorem 10.1 and Lemma 10.2 | Recursion with a varying number of stages need not preserve primitive recursiveness. | The preceding component exponent never sets a queried format. The format majorant is iterated first. The exponent bounds are then evaluated in reverse order. Section 10.1 recovers singular scalar values by component selection and closure. |
| Proposition 11.1 | Projecting a full graph can give both square roots. Definable choice can select the wrong one. | Freeze the input and earlier states. Analytic continuation in the single current state gives uniqueness on each fiber component. Incidences and continuity identify a constant component label over each connected base cell, without using later graphs as predicates. |

The slit-plane example in §11.3 breaks continuation with only finite smoothness. In §11.6 the domain and image of the solution and the restriction domain are all fixed. The example still produces $2n-1$ intersections at bounded local rule cost. This refutes that cost convention. Section 11.1 also gives a diagonal in four variables that cannot be generated from the printed LN atoms by (7) alone. It compares finite derivations and specifies an exhaustive syntax with permutations.

## Credit and overlap

[Binyamini](https://arxiv.org/abs/2405.16963v1) already gives effective LN zero counts and single-index effective o-minimality. He suggests the reduction to a sharp LN base. The proposed analytic advance is polynomial dependence on test degree at fixed original LN format, uniformly in modulus. Section 3 invokes his [trajectory multiplicity bound](https://arxiv.org/pdf/1406.1858v2#page=4).

[Speissegger](https://arxiv.org/pdf/math/9710220#page=6) gives a close predecessor for the extremum and transverse-curve argument. [Lion and Rolin](https://www.numdam.org/item/AFST_1998_6_7_1_93_0/), [Wilkie](https://doi.org/10.1007/s000290050052) and [Berarducci and Servi](https://doi.org/10.1016/j.apal.2003.08.001) are key precedents for limits, frontiers and complements. [Binyamini and Vorobjov](https://arxiv.org/abs/2004.06411v2) and [Binyamini, Novikov and Zak](https://arxiv.org/pdf/2209.10972v2#page=17) developed projected-component and sharp decomposition methods.

[Binyamini, Carmon and Novikov, Theorem 1.4](https://arxiv.org/pdf/2609.20668v1#page=6) already gives sharpness after adjoining unrestricted exponentiation to an analytically generated sharp base with sharp cell decomposition and restricted exponentiation. The present draft constructs its LN base and gives a direct proof with specified generator costs. No claim of priority for sharp exponentiation or the general strategy is intended.

## Reproducibility

All eight [example checks](checks/) passed with Python 3.12.16. The signed-boundary check covered 34,432 flags. Deleting flags through a collapsed edge gave a wrong result at 737 of 2,754 grid points. The domain check covered 1,088 signs. The fixed-restriction check covered 14,405 rational roots. The Chebyshev check covered 90 compositions and root counts.

The standalone LaTeX was rebuilt in an empty directory with Tectonic 0.17.0. All 61 pages matched the distributed PDF when rendered at 72 dpi, and the internal links resolved. The mathematical arguments are in the manuscript. The [subsequent Lean proof](../../docs/SharpLN.md) establishes the LN exponential theorem and the two estimates in Lemma 2.1 and Theorem 4.1. Parts of that proof differ from the manuscript. Lean defines local complex multiplicity by nearby regular fibers. The claims for the full Pfaffian expansion remain unverified in Lean.
