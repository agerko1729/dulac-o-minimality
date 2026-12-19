# Credits and sources

## Questions and scope

Dmitry Novikov posed the two questions answered in the [Dulac paper](papers/dulac/paper.pdf).
One concerns simultaneous o-minimality for individual analytic Dulac maps.
The other concerns graphs in which the coefficients of a polynomial field vary
along with the inlet coordinate. Theorems 1.1 and 1.2 specify the singularities,
domains and section coordinates covered here.

## Mathematical and formal sources

| Contribution | Sources and attribution |
| --- | --- |
| Finiteness, projection counting and endpoint equations | [OpenAI, *Uniform bounds for planar polynomial limit cycles*](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/uniform-bounds-for-planar-polynomial-limit-cycles-September-24-2026/uniform-bounds-for-planar-polynomial-limit-cycles-September-24-2026.pdf), especially Theorems 5.7 and 11.2. The main text uses the formulations in [*Uniform finiteness of limit cycles of planar polynomial vector fields*](https://github.com/agerko1729/hilbert-16-uniform/blob/b415e7ba0ec3fc30b65fb2a4bc1564c7a0f9f2b2/paper/H16-journal-article.pdf), especially Theorems 3.10, 10.3 and 13.1 and Proposition 4.34. |
| Formal finiteness and passage theorems | [Hilbert16](https://github.com/agerko1729/hilbert-16-uniform/tree/b415e7ba0ec3fc30b65fb2a4bc1564c7a0f9f2b2), maintained by Alex Gerko. Its [source record](https://github.com/agerko1729/hilbert-16-uniform/blob/b415e7ba0ec3fc30b65fb2a4bc1564c7a0f9f2b2/formalization.yaml) identifies a private anonymous 944-page manuscript as the source formalized using OpenAI Codex. The public preprint and the exposition have different numbering and scope. The private manuscript is unnecessary for building this project. |
| O-minimality of the common expansion | [A. J. Wilkie's complement theorem](https://doi.org/10.1007/s000290050052). A substantial part of the Lean proof is an adaptation of [Artem Chernikov's Abel project](https://github.com/archernikov/abel-formalization/tree/e5c3d233c4bd4220ec3b8e52a05ff6e42c2ef3a3), including arguments of Jean-Yves Charbonnel and Steve Maxwell. See the [changes and mathematical sources](Wilkie/NOTICE.md) and the [map of 234 adapted files](Wilkie/FILES.md). |
| Analytic preparation, flows and plane dynamics | Alex Gerko's [Dulac library](https://github.com/agerko1729/dulac-finiteness/tree/ee7e4436647001309c77e6c2b99fa5a13893dc97) supplies 15 [locally adapted modules](DulacOmin/Vendor/NOTICE.md). Hilbert16 in turn includes 31 modules from [an earlier Dulac revision](https://github.com/agerko1729/dulac-finiteness/tree/a907dbd98ab35dcbb78eade4029bd3110484548b). The analytic flow and passage code draws on Gerko's [FourCycles library](https://github.com/agerko1729/hilbert-16-quadratic). |
| Separation and winding | [A. G. Khovanskii's planar Rolle argument](https://www.math.utoronto.ca/askold/1984-Sib_mat-zj-3English.pdf), [Heinz Hopf's turning and chord argument](https://www.numdam.org/item/CM_1935__2__50_0/) and the [Dulac turning proof](https://github.com/agerko1729/hilbert-16-uniform/blob/b415e7ba0ec3fc30b65fb2a4bc1564c7a0f9f2b2/Dulac/Dynamics/Turning.lean). [Rado Kirov's Jordan curve formalization](https://github.com/rkirov/jordan_pick/tree/7905cd4c75038b823a8204e5474996905dd50800) follows [Ryuji Maehara's proof](https://doi.org/10.1080/00029890.1984.11971517). |
| Analytic resolution in Theorem 8.2 | [Ilyashenko, introduction, item 7](https://doi.org/10.1070/RM1985v040n06ABEH003701) states the resolution theorem and credits [Ivar Bendixson](https://doi.org/10.1007/BF02403068), [Freddy Dumortier](https://doi.org/10.1016/0022-0396%2877%2990136-X) and [Jean-François Mattei and Robert Moussu](https://doi.org/10.24033/asens.1393). The original Lean proof takes geometric resolution as input. The [later proof](papers/speissegger/formal/AnalyticSaddle.lean) uses monotone passages and the orbital chart. |
| Proof infrastructure | The [Lean](https://lean-lang.org/) and [Mathlib](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679) developers and contributors. All transitive Lake revisions are in the [manifest](lake-manifest.json). |

The source papers compare their counting argument with earlier work
of Gabrielov, Bierstone and Milman, and Khovanskii. They also discuss
[Ilyashenko and Yakovenko's work on polycycle matching](https://doi.org/10.1090/trans2/165/02).
The introduction and bibliography of the paper put the results alongside
earlier work by Mourtada and Moussu, Kaiser, Rolin and Speissegger, Marín and
Villadelprat, Speissegger, Galal, Kaiser and Speissegger, Ilyashenko, and
Rolin, Sanz and Schäfke. The latter authors credit earlier examples
of incompatible o-minimal expansions to
[Rolin, Speissegger and Wilkie](https://eprints.maths.manchester.ac.uk/934/).
The paper uses van den Dries's treatment of o-minimal topology.

## Work in this repository

The [proof guide](docs/Proofs.md) explains how the inputs above yield both
o-minimality results. The additional developments include a language with
symbols for physical first-hit graphs, recovery of trajectories by tangency
with fixed parameters, joint first returns and an index argument with
transverse corners. The Lean examples include the power law at a
linear saddle, recovery of the exponential at a saddle-node, a family
in which two equilibria coalesce and the rotating focus.

Besides the two sets of adapted modules listed above, the subdivision,
rescaling, finite boundary decomposition, analytic event times, time changes,
crossing, angle and compactness arguments use earlier Hilbert16 and Dulac
proofs. See the source references in `DulacOmin/`. The
[audit script](Audit.lean) adapts Gerko's traversal of proof dependencies.
[OpenAI Codex](https://openai.com/codex/) was used extensively to develop
the arguments, write Lean proofs, merge and revise the manuscripts and
perform the three [internal reviews](docs/Review.md). Attribution of a
question or a source does not imply review or endorsement of this work.

## Correspondence maps and almost regular germs

The [paper on Speissegger’s conjectures](papers/speissegger/speissegger-arxiv.pdf) builds on
OpenAI’s isolated-zero results, the Hilbert16 exposition and the Dulac
project. Section 1 and the [review](papers/speissegger/REVIEW.md) trace the
original conjectures, identify earlier results on transitions and germs,
and distinguish the new claims. The [Lean guide](papers/speissegger/anc/README.txt)
gives pinned revisions and the location of the upstream notices in the
source archive. Appendix B describes the use of OpenAI Codex.

## Kneser's tetration

The [standalone Lean project](papers/kneser/README.md) adapts
[Artem Chernikov's proof and formalization](https://github.com/archernikov/abel-formalization/tree/acf1a5a138aa966e1380e4af3100e6c286d00fe6)
for the shifted exponential. It has its own copy of the supporting library
and its own pinned dependencies. See the [list of modified sources](papers/kneser/lean/UPSTREAM.md)
and the [discussion of prior work and the review](papers/kneser/REVIEW.md).
Sections 1 and 10 of the [paper](papers/kneser/paper.pdf) describe the
mathematical and formal contributions and the use of OpenAI Codex.

## Supplementary proofs

OpenAI Codex developed the [supplementary Lean proofs and checks](docs/Extensions.md)
using the papers and earlier formalizations in this repository. The sharp
filtration results build on the [SharpLN proof and its source notes](docs/SharpLN.md).
The [Kneser comparison](papers/kneser/formal/README.md) uses the geometric
coordinate from the separate proof project.

## Licenses

- [0BSD](LICENSE) covers the original project software. The [Dulac notice](DulacOmin/Vendor/NOTICE.md) retains the upstream 0BSD terms.
- [Apache 2.0](Wilkie/LICENSE) covers `Wilkie/` and `Wilkie.lean`.
- [Apache 2.0](papers/kneser/lean/LICENSE) covers the separate proof project under `papers/kneser/lean/`.
- External packages retain their own licenses. The software licenses do not grant a license to the paper or to other cited publications.

## Log-Noetherian exponential project

The separate [research draft](papers/sharp-ln/README.md) and [Lean development](docs/SharpLN.md) are AI-assisted. The latter builds on Mathlib and uses Binyamini's LN presentation formats and the sharp rules of Binyamini, Novikov and Zak. The [proof guide](docs/SharpLN.md#sources) cites mathematical sources and records which claims remain open. [SharpLNAudit.lean](SharpLNAudit.lean) adapts the private-dependency traversal in [Audit.lean](Audit.lean), originating in Alex Gerko's [Hilbert16 audit](https://github.com/agerko1729/hilbert-16-uniform/blob/b415e7ba0ec3fc30b65fb2a4bc1564c7a0f9f2b2/scripts/Audit.lean) under 0BSD.
