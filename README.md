# A common o-minimal structure for Dulac maps and first returns

[Read the paper (PDF)](paper/paper.pdf) · [LaTeX](paper/paper.tex) · [Main Lean theorems](DulacOmin/Theorems.lean) · [Proof guide](docs/Proofs.md)

The paper answers two questions of **Dmitry Novikov**. Can one name the
Dulac maps of individual analytic fields together and still define only
finite unions of points and intervals on the real line? Can one also
name graphs in which the polynomial coefficients vary along with the
inlet coordinate?

Theorems 1.1 and 1.2 give affirmative answers at hyperbolic saddles and
isolated saddle-nodes. The family result is local in both the parameters
and the plane. The reference equilibrium need not persist. In any fixed
degree the same expansion also defines regular first returns to connected
definable sets, membership in a common periodic orbit and isolation of
that orbit as a limit cycle.

## Kneser's tetration

[Paper and Lean project](papers/kneser/README.md) · [PDF](papers/kneser/paper.pdf) · [Lean statement](papers/kneser/lean/CrossCheck/Challenge.lean) · [Proof guide](papers/kneser/lean/PROOF.md)

Adjoining Kneser's real base-$e$ tetration to $\mathbb R_{\mathrm{an},\exp}$
preserves o-minimality. The proof adapts Artem Chernikov's transexponential
o-minimality argument. Lean constructs the unique Abel map specified by
the geometry of Kneser's region and proves the full first-order result.
Section 9 of the paper identifies this map with Kneser's 1950 construction.
The Lean project has its own Lake build in [papers/kneser/lean](papers/kneser/lean).

## Separate research drafts

[Effective sharp o-minimality of log-Noetherian exponential and Pfaffian structures](papers/sharp-ln/README.md) · [PDF](papers/sharp-ln/paper.pdf) · [Review](papers/sharp-ln/REVIEW.md)

[Effective sharp o-minimality of algebraic period functions](papers/sharp-periods/README.md) · [PDF](papers/sharp-periods/paper.pdf) · [Review](papers/sharp-periods/REVIEW.md)

These AI-assisted manuscripts propose proofs. The Lean development below
concerns the Dulac project. It does not verify either research draft.

## What Lean proves

Start with [`DulacOmin.physical_maps`](DulacOmin/Theorems.lean). Lean fixes
one first-order expansion before quantifying over fields, sectors, parameter
dimensions and degrees. It proves o-minimality with arbitrary real
parameters and gives relation symbols for the physical first-hit graphs.
`DulacOmin.common_expansion` collects the geometric results.

Both main theorems are proved without assuming a component bound, a
complement theorem or a passage theorem. Their proofs use the results
of earlier projects identified [below](#sources). The appendix explains
the difference between the expansion constructed in the main text and
the one constructed in Lean. Each suffices for both theorems.

**Scope of Theorem 8.2.** For a general analytic topological saddle the
Lean result assumes the existence of a proper planar resolution. It
derives the invariance and local dynamical properties needed after
resolution. The polynomial case and both main theorems need no such
hypothesis.

## Check the proofs

Use the [pinned Lean toolchain](lean-toolchain) and [Lake revisions](lake-manifest.json).
From the repository root run

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

The first build includes several thousand modules from Hilbert16. The
[verification record](docs/Verification.md) gives the audit results and
instructions for replaying exported proofs. The [review record](docs/Review.md)
describes the three internal rounds of correctness and readability review.

## Sources

The proofs use OpenAI's work on uniform bounds for polynomial limit cycles
and the [Hilbert16](https://github.com/agerko1729/hilbert-16-uniform) and
[Dulac](https://github.com/agerko1729/dulac-finiteness) projects maintained
by Alex Gerko. The complement proof adapts
[Artem Chernikov's formalization](https://github.com/archernikov/abel-formalization)
of arguments of Wilkie, Charbonnel and Maxwell. The project also uses
Mathlib and [Rado Kirov's formalization](https://github.com/rkirov/jordan_pick)
of the Jordan curve theorem. OpenAI Codex was used in developing the
proofs, writing the paper and conducting the reviews.

See the [credits, source revisions and licenses](CREDITS.md). The original
software for the Dulac project uses 0BSD. The Wilkie library and the
[Kneser proof library](papers/kneser/lean/LICENSE) use Apache 2.0. These software
licenses do not cover the paper.
