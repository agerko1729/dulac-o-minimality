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

## Log-Noetherian functions and exponentiation

[Effective sharp o-minimality of log-Noetherian exponential and Pfaffian structures](papers/sharp-ln/README.md) · [PDF](papers/sharp-ln/paper.pdf) · [Review](papers/sharp-ln/REVIEW.md)

[Main Lean theorems](SharpLN/MainTheorem.lean) · [Proof guide](docs/SharpLN.md) · [Statement and axiom checks](SharpLNAudit.lean)

`SharpLN.sharp_ln_exp_original` proves effective sharp o-minimality
and sharp cylindrical cell decomposition for the real field with
log-Noetherian graphs and unrestricted exponentiation. The bounds
are polynomial in degree and primitive recursive in the original
LN format. Lean also proves the all-dimensional fiber estimate of
Lemma 2.1 and the modulus-uniform multiplicity bound of Theorem 4.1.

This is an AI-assisted formalization. The [guide](docs/SharpLN.md)
explains the changes to the proof and how to check the statements.
The Pfaffian claims of the separate manuscript remain unverified
in Lean. Build the library with `lake build SharpLN`.

## What Lean proves for Dulac maps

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
software uses 0BSD. The Wilkie library uses Apache 2.0. These software
licenses do not cover the paper.
