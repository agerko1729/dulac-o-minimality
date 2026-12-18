# O-minimality

An expansion of the real field is **o-minimal** if every subset of the line
definable in it is a finite union of points and intervals. Which functions
and relations can we add while preserving this property? How does the
complexity of a defining formula bound the number of connected components?

## Papers and proof status

| Paper (PDF) | Manuscript on GitHub | Lean verification |
| --- | --- | --- |
| [Dulac maps and first returns](papers/dulac/paper.pdf) | [`main`](papers/dulac/README.md) | [Theorems 1.1 and 1.2 verified](docs/Verification.md) |
| [Correspondence maps and almost regular germs](papers/speissegger/speissegger-arxiv.pdf) | [`main`](papers/speissegger/README.md) | [Lean verification and scope](papers/speissegger/main.tex#L3246) · [Check results](papers/speissegger/verification.txt) |
| [Kneser’s tetration](papers/kneser/paper.pdf) | [`main`](papers/kneser/README.md) | [Main theorem verified](papers/kneser/lean/PROOF.md) |
| [Log-Noetherian and Pfaffian structures](papers/sharp-ln/paper.pdf) | [`main`](papers/sharp-ln/README.md) | [Partial proofs in draft PR #2](https://github.com/agerko1729/o-minimality/pull/2) |
| [Algebraic period functions](papers/sharp-periods/paper.pdf) | [`main`](papers/sharp-periods/README.md) | No Lean proof · [Computational checks](papers/sharp-periods/checks/) |

## Dulac maps and first returns

[PDF](papers/dulac/paper.pdf) · [LaTeX](papers/dulac/paper.tex) · [Lean theorems](DulacOmin/Theorems.lean) · [Proofs and build instructions](papers/dulac/README.md)

One o-minimal expansion defines the local passages of analytic planar vector
fields at hyperbolic saddles and isolated saddle-nodes. For polynomial
families, the coefficients and the starting point can vary jointly. In each
fixed degree the same expansion defines regular first returns to connected
definable sets and detects which periodic orbits are limit cycles.

**Lean verifies Theorems 1.1 and 1.2**, answering two questions of Dmitry
Novikov. The extension to general analytic topological saddles in Theorem 8.2
assumes a proper planar resolution in Lean.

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
Lean proofs. They cover the Puiseux reduction and the stratification of
a single field. For polynomial families they give section sets definable
in the pure ordered real field. The uniform stratification argument and
the Tarski–Seidenberg step are given in prose.

## Kneser’s tetration

[PDF](papers/kneser/paper.pdf) · [LaTeX](papers/kneser/paper.tex) · [Lean statement](papers/kneser/lean/CrossCheck/Challenge.lean) · [Proofs and build instructions](papers/kneser/README.md)

Adding Kneser’s real base-$e$ tetration on $(-2,\infty)$ to the real field
with restricted analytic functions and unrestricted exponentiation preserves
o-minimality. The proof adapts an argument of Artem Chernikov.

**Lean verifies existence, uniqueness and o-minimality** for the function
specified by the geometry of Kneser’s region. Section 9 of the paper proves
that this function agrees with Kneser’s 1950 construction. That comparison
is outside the formal proof.

## Sharp o-minimality for log-Noetherian and Pfaffian structures

[PDF](papers/sharp-ln/paper.pdf) · [LaTeX](papers/sharp-ln/paper.tex) · [Review and examples](papers/sharp-ln/README.md) · [Partial Lean proofs](https://github.com/agerko1729/o-minimality/pull/2)

This draft proposes effective sharp o-minimality and cell decomposition for
log-Noetherian functions with unrestricted exponential and for the Pfaffian
extensions specified in the paper. At fixed format $F$, the proposed bound
on the number of connected components is polynomial in the degree $D$,
with a primitive recursive exponent depending on $F$.

**Lean verification is partial.** The proofs in PR #2 cover special cases
and show how a bound on regular zeros in ordinary polydiscs would extend
to annuli. Neither main theorem has a Lean proof.

## Sharp o-minimality for algebraic periods

[PDF](papers/sharp-periods/paper.pdf) · [LaTeX](papers/sharp-periods/paper.tex) · [Review and examples](papers/sharp-periods/README.md) · [Bounds calculator](papers/sharp-periods/checks/period_bounds.py)

This draft proposes effective sharp o-minimality and cell decomposition for
single-valued branches of algebraic periods on semialgebraic domains.
The proposed graph bounds are explicit in the equations of the family,
the differential form, the coefficient map and the branch domain.
The optimal graph bound remains open.

**There is no Lean proof.** The scripts check the numerical bounds and examples.

## Builds, sources and licenses

The [root Lake project](docs/Verification.md) checks the Dulac results.
[Kneser’s proof](papers/kneser/README.md#rebuild-and-verify) and
[the proofs of Speissegger’s conjectures](papers/speissegger/anc/README.txt)
have separate builds.
The two sharp o-minimality drafts have not had independent peer review.

OpenAI Codex assisted with the manuscripts, proofs and internal reviews.
See the [credits and licenses](CREDITS.md) for sources, pinned revisions and
software terms. The software licenses do not cover the manuscripts.
