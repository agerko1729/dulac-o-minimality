# O-minimality

An expansion of the real field is **o-minimal** if every subset of the line
definable in it is a finite union of points and intervals. Which functions
and relations can we add while preserving this property? How does the
complexity of a defining formula bound the number of connected components?

## Papers and proof status

Four of the five papers have Lean proofs of their main statements.
The general theorem on algebraic periods is still open in Lean.
The linked statements specify the hypotheses and scope of each proof.

| Paper (PDF) | Manuscript on GitHub | Lean verification |
| --- | --- | --- |
| [Dulac maps and first returns](papers/dulac/paper.pdf) | [Guide](papers/dulac/README.md) | [Theorems 1.1 and 1.2](docs/Verification.md) · [Theorem 8.2 without resolution](papers/speissegger/formal/SaddleCheck.lean) |
| [Correspondence maps and almost regular germs](papers/speissegger/speissegger-arxiv.pdf) | [Guide](papers/speissegger/README.md) | [Original checks](papers/speissegger/verification.txt) · [Joint stratification, progression and semialgebraic sections](papers/speissegger/formal/ExtensionsQuestion.lean) |
| [Kneser’s tetration](papers/kneser/paper.pdf) | [Guide](papers/kneser/README.md) | [Main theorem](papers/kneser/lean/PROOF.md) · [Comparison with the original construction](papers/kneser/formal/README.md) |
| [Log-Noetherian and Pfaffian structures](papers/sharp-ln/paper.pdf) | [Guide](papers/sharp-ln/README.md) | [Pfaffian Theorem 1.1](docs/SharpPfaffian.md) · [LN-exponential Theorem 1.2](docs/SharpLN.md) |
| [Algebraic period functions](papers/sharp-periods/paper.pdf) | [Guide](papers/sharp-periods/README.md) | [Explicit integral bounds and relative periods](papers/sharp-periods/formal/README.md) |

## Dulac maps and first returns

[PDF](papers/dulac/paper.pdf) · [LaTeX](papers/dulac/paper.tex) · [Lean theorems](DulacOmin/Theorems.lean) · [Proofs and build instructions](papers/dulac/README.md)

One o-minimal expansion defines the local passages of analytic planar vector
fields at hyperbolic saddles and isolated saddle-nodes. For polynomial
families, the coefficients and the starting point can vary jointly. In each
fixed degree the same expansion defines regular first returns to connected
definable sets and detects which periodic orbits are limit cycles.

**Lean verifies Theorems 1.1 and 1.2**, answering two questions of Dmitry
Novikov. A [supplementary proof](papers/speissegger/formal/AnalyticSaddle.lean)
of Theorem 8.2 handles analytic topological saddles directly from an orbital
chart, in the same expansion. It needs no planar resolution.

## Correspondence maps and almost regular germs

**Research preprint · Independent human review pending**

[PDF](papers/speissegger/speissegger-arxiv.pdf) · [LaTeX](papers/speissegger/main.tex) · [Lean statement](papers/speissegger/anc/MethodsClaims.lean) · [Proofs and build instructions](papers/speissegger/README.md)

Theorem A answers two conjectures from Speissegger’s 2022 lectures.
One o-minimal expansion defines the full geometric correspondence graphs
of analytic fields on the sphere, their scalar endpoint germs and short
representatives of all almost regular germs. Theorem B gives joint
definability of maximal solutions in the parameters and initial data
for globally subanalytic scalar equations with continuously differentiable
right sides on open phase fibres. Theorem C gives a **local** version
of the 2018 proposal. Extra turns between distinct sections can destroy
joint definability.

[Appendix B (pp. 38–41)](papers/speissegger/speissegger-arxiv.pdf#page=38)
and the [review](papers/speissegger/REVIEW.md) explain the scope of the
archived Lean proofs. The [supplement](docs/Extensions.md) proves
uniform stratification, joint progression on the sphere and real
Tarski–Seidenberg. For scalar ODEs, one jointly definable equation
describes local passages and is analytic in the endpoints. The polynomial
sections are semialgebraic jointly in the coefficients and section coordinates.

## Kneser’s tetration

[PDF](papers/kneser/paper.pdf) · [LaTeX](papers/kneser/paper.tex) · [Lean statement](papers/kneser/lean/CrossCheck/Challenge.lean) · [Proofs and build instructions](papers/kneser/README.md)

Adding Kneser’s real base-$e$ tetration on $(-2,\infty)$ to the real field
with restricted analytic functions and unrestricted exponentiation preserves
o-minimality. The proof adapts an argument of Artem Chernikov.

**Lean verifies existence, uniqueness and o-minimality** for the function
specified by the geometry of Kneser’s region. The
[supplementary identification](papers/kneser/formal/KneserHistoryQuestion.lean)
connects the normalized logarithmic construction in §9 to this function.

## Sharp o-minimality for log-Noetherian and Pfaffian structures

[PDF](papers/sharp-ln/paper.pdf) · [LaTeX](papers/sharp-ln/paper.tex) · [Review and examples](papers/sharp-ln/README.md) · [LN proof and audit](docs/SharpLN.md)

The [SharpPfaffian proof](docs/SharpPfaffian.md) establishes **Theorem 1.1**
for the analytic Pfaffian extension of the LN structure. The derivative
rules use only the indicated prefixes and need be defined only at the
attained arguments. A single filtration has sharp cylindrical cell
decomposition and a component bound $(D+2)^{e(F)}$. The exponent is
primitive recursive in the format. Original LN graphs receive their
degree-one charges. A family of Pfaffian presentations receives the same
charges under the paper's common cost bound.

The [SharpLN proof](SharpLN/MainTheorem.lean) establishes **Theorem 1.2**
for LN graphs with unrestricted exponentiation. The
[scalar example](papers/sharp-ln/README.md#scalar-equations-in-lean)
shows why a charge on just a small restriction of each derivative rule
cannot give a uniform bound for an entire family.

## Sharp o-minimality for algebraic periods

[PDF](papers/sharp-periods/paper.pdf) · [LaTeX](papers/sharp-periods/paper.tex) · [Review and examples](papers/sharp-periods/README.md) · [Bounds calculator](papers/sharp-periods/checks/period_bounds.py)

This draft proposes effective sharp o-minimality and cell decomposition for
single-valued branches of algebraic periods on semialgebraic domains.
The proposed graph bounds are explicit in the equations of the family,
the differential form, the coefficient map and the branch domain.
The optimal graph bound remains open.

**Lean verification is partial.** The [period proofs](papers/sharp-periods/formal/README.md)
cover Legendre periods, transported zero-forms, exact relative one-forms
with a supplied primitive, and polynomial integrals on the real line.
They also cover sharp cell decomposition, quantified branch domains
and the index-zero obstruction for cylindrical partitions.
Lean now gives the manuscript’s numerical format and degree bounds for
[semialgebraic integrals in arbitrary dimension](docs/SharpPeriods.md#semialgebraic-integrals-in-arbitrary-dimension)
and [transported relative periods](docs/SharpPeriods.md#transported-integration-pairings)
specified by ambient forms. The remaining gaps concern the passage
from algebraic charts and diagrams and the identification of the
period reduct.

## Builds, sources and licenses

The [root Lake project](docs/Verification.md) builds the Dulac,
LN-exponential, Legendre and partition proofs. The
[supplementary checks](docs/Extensions.md) build and audit the additional
results for each paper.
[Kneser’s proof](papers/kneser/README.md#rebuild-and-verify) and
[the proofs of Speissegger’s conjectures](papers/speissegger/anc/README.txt)
have separate builds.
The two sharp o-minimality drafts have not had independent peer review.

OpenAI Codex assisted with the manuscripts, proofs and internal reviews.
See the [credits and licenses](CREDITS.md) for sources, pinned revisions and
software terms. The software licenses do not cover the manuscripts.
