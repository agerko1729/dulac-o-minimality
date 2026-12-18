# Review of the Kneser preprint

**Outcome.** Four rounds of adversarial review led to revisions. The last round found attribution and exposition problems. After revision the reviewers reported no outstanding objection to the title theorem. All reviewers were AI sessions using the same underlying model. Their judgments are distinct from the machine checks and do not establish priority or count as independent human refereeing.

## Earlier rounds

1. The article separated the geometric specification proved in Lean from the comparison with Kneser's 1950 construction. It explained the choice of logarithm, passage to arbitrary formulas and the distinction between the sequence index and the stage in the descent.
2. A reviewer challenged a boundary claim for an infinite union of translated cells in §9. The revised argument proves the needed equality of interiors by excluding distant cells locally and applying the open mapping theorem. The reviewer rechecked this argument.
3. New reviewers reexamined the comparison, corrected the discussion of convergence near the closed analytic cube and distinguished the derivative identity from the error in interpolation. A reader checked the revision and a separate reviewer checked the verification evidence.

## Fourth round

Four reviewers read the same frozen manuscript separately. They were asked to find counterexamples, missing implications, unreadable steps and uncredited precedents. A fresh reviewer challenged the mathematical revisions. The attribution reviewer and final reader checked the responses. The [record](checks/round4.json) identifies the initial, intermediate and final TeX files by digest.

| Question | Result and change |
| --- | --- |
| Does the real proof need regularity of the zeros for both height bounds? | The lower bound uses the Jacobian. Proposition 6.5 now gives the upper bound for arbitrary sequence data satisfying convergence, ordering, power gaps and initial jet estimates. The one-variable consequence illustrates this distinction. |
| Can specializing the listed generators lose height? | Yes. Remark 6.2 shows two equations collapsing to one. Contracting the whole ideal retains the missing equation. The proof distinguishes stabilization of the coefficient ideals, of the weight sum and of the polynomial. An example explains the coefficient $1/12$ in the Lie calculation. |
| Is the limit of the integral the integral of the limiting kernel? | At the vertices the kernel tends to zero away from the endpoint but its integral has a nonzero limit. Section 7 states both endpoint rules and the truncation error for exact operator iterates. |
| Can the comparison of the two conformal constructions choose a different inverse branch? | Section 9 identifies the principal logarithm iterates using the Koenigs coordinate and explains which adjacent cells cover the remaining parts of the two half-disks. The additive shift is $+2$. This part is on paper. |
| Can the reader identify the exact Lean input and the proof of each claim? | Section 10 prints the source digest and commands. The [proof guide](lean/PROOF.md) links to the relevant declarations. The proof of uniqueness in Lean uses a removable singularity and the identity theorem at infinity. The extra coefficient evaluation and the one-variable illustration are on paper. |

## Prior work

* **Principal source.** [Artem Chernikov](https://github.com/archernikov/abel-formalization/tree/acf1a5a138aa966e1380e4af3100e6c286d00fe6) proved transexponential o-minimality for a shifted exponential. The proof and supporting Lean library here rely extensively on his work. Section 1 identifies the reductions and algebraic arguments adapted for ordinary exponentiation. The comparison concerns the public formalization. Of the 568 modules under `AbelFormalization`, 515 match that revision up to line endings, 51 carry modification notices and two are additions. See [UPSTREAM.md](lean/UPSTREAM.md) and the [license](lean/LICENSE).
* **Exponential boundedness.** The earlier draft credited van den Dries and Miller with the proof. Their [correction](https://doi.org/10.1007/BF02762093) directs readers to the work of [van den Dries, Macintyre and Marker](https://doi.org/10.1112/S0024610797005437). The article credits the question and the proof separately.
* **Ordinary exponential iteration.** Section 1 discusses [Padgett's joint approach with Bagayoko and Kaplan](https://logic.leeds.ac.uk/events/adele-padgett-mcmaster-university/) using Lion's criterion, and [Fu's conditional result](https://arxiv.org/abs/2604.03477v2) over the analytic-exponential field. Section 2 credits [Szekeres](https://doi.org/10.1017/S1446788700026902) for the periodic reparametrization. The comparison of two solutions and the one-variable illustration in §6 are related to [Boshernitzan's Hardy field and growth results](https://gdz.sub.uni-goettingen.de/download/pdf/PPN356261603_0030/LOG_0031.pdf#page=4). His estimates also imply the one-variable bound.
* **Complex analysis.** The article credits [Kneser's announced vertex expansion](https://gdz.sub.uni-goettingen.de/download/pdf/PPN243919689_0187/LOG_0008.pdf#page=13), [Trappmann and Kouznetsov's uniqueness method](https://arxiv.org/abs/1006.3981), [Kouznetsov's integral approach](https://doi.org/10.1090/S0025-5718-09-02188-7) and [2008 suggestion](https://www.tetrationforum.org/printthread.php?tid=211), and [Paulsen and Cowgill](https://doi.org/10.1007/s10444-017-9524-1). Section 7 solves a linear equation for a common density on the chord and arc by a contraction estimate.

## Verification

The original verification rebuilt all 710 project modules from a source archive in an empty directory using a pinned third-party cache. It checked 17 literal proposition types and audited the dependencies of 49 named theorems. The formal result uses the geometric characterization and the full language in [Challenge.lean](lean/CrossCheck/Challenge.lean).

In the fourth round all 715 Lean files matched the previously verified sources. We recompiled the eight project statement modules, the separate challenge and its proof adapter from the tree prepared for upload. The proof library objects came from the clean build. A transient toolchain read failure during compilation cleared on retry. Both exports were byte-identical to the verified ones.

A separate run from the unpacked portable archive repeated the recursive statement comparison and all three kernel checks without loading project or Mathlib object files. The comparator counts 77,009 declarations. Lean4Lean counts 74,483, grouping constructors and recursors with their inductive types and the four quotient primitives as one. The [replay log](checks/replay.txt) records all four passes. The [original control results](checks/controls.json) show rejection of a different height shift and of interpreting all analytic symbols as zero.
