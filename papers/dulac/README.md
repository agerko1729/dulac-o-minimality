# A common o-minimal structure for Dulac maps and first returns

[Read the paper (PDF)](paper.pdf) · [LaTeX](paper.tex) · [Lean theorems](../../DulacOmin/Theorems.lean) · [Proof guide](../../docs/Proofs.md)

Dmitry Novikov asked whether the Dulac maps of individual analytic fields
can be named together in one o-minimal expansion, and whether the coefficients
of a polynomial field can vary along with the inlet coordinate.

Theorems 1.1 and 1.2 answer both questions affirmatively at hyperbolic
saddles and isolated saddle-nodes. The family result is local in the
parameters and in the plane. The reference equilibrium need not persist.
For polynomial fields of any fixed degree the same expansion defines regular
first returns to connected definable sets, membership in a common periodic
orbit and isolation of that orbit as a limit cycle.

## What Lean proves

[`DulacOmin.physical_maps`](../../DulacOmin/Theorems.lean) fixes one
expansion before quantifying over fields, sectors, parameter dimensions
and degrees. It gives relation symbols for the physical first-hit graphs
and proves o-minimality with arbitrary real parameters.
`DulacOmin.common_expansion` collects the geometric results.

Both main theorems are proved without assuming a component bound, a
complement theorem or a passage theorem. Appendix A and the
[proof guide](../../docs/Proofs.md) explain the two constructions of the
expansion. Each suffices for the main theorems. Whether they define exactly
the same sets is open.

For general analytic topological saddles, the original proof of Theorem 8.2
takes a proper planar resolution as input. The
[supplementary proof](../speissegger/formal/AnalyticSaddle.lean) removes
that premise, using the orbital chart and the later Speissegger results.
It applies at an arbitrary centre and gives actual first hits in the same
expansion. Run the [Speissegger check](../../docs/Extensions.md) for this proof.

## Check the proofs

Use the [pinned Lean toolchain](../../lean-toolchain) and
[Lake revisions](../../lake-manifest.json). Run these commands from the
**repository root**.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

The first build includes several thousand modules from Hilbert16.
The [verification record](../../docs/Verification.md) gives the audit
results and instructions for replaying exported proofs. The
[review record](../../docs/Review.md) describes the three internal reviews
and lists the hashes of the reviewed manuscript files.

## Sources

The proofs use OpenAI's work on uniform bounds for polynomial limit cycles
and the [Hilbert16](https://github.com/agerko1729/hilbert-16-uniform) and
[Dulac](https://github.com/agerko1729/dulac-finiteness) projects maintained
by Alex Gerko. The complement proof adapts
[Artem Chernikov's formalization](https://github.com/archernikov/abel-formalization)
of arguments of Wilkie, Charbonnel and Maxwell. The project also uses Mathlib
and [Rado Kirov's formalization](https://github.com/rkirov/jordan_pick) of
the Jordan curve theorem. See the [credits and licenses](../../CREDITS.md)
for the source revisions and the role of OpenAI Codex.
