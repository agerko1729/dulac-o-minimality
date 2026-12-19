# Comparing the two constructions of Kneser's coordinate

[`Short.Kneser.History.identification`](KneserComparison.lean) proves the
closed proposition [`Identification`](KneserHistoryQuestion.lean) for §9 of
the [paper](../paper.pdf). The normalized real coordinate is $\Psi=A+2$,
where $A$ satisfies the release [geometric specification](../lean/Short/KneserSpec.lean).
For $t>-2$, $\Psi^{-1}(t+2)$ equals the release function
[`Short.Kneser.T`](../lean/Short/UnconditionalStatement.lean).

## What the statement compares

Write $L$ for the upper fixed point $\zeta$ and $\Omega^+$ for the nonreal
upper part of the initial region, including both edges. The proof constructs
the normalized Koenigs function $\chi$, its logarithmic branch $\psi$ on
$\Omega^+$ and a conformal uniformizer $\rho$. For **every** choice
satisfying these specifications, $\rho\circ\psi=F+d$ on $\Omega^+$ for
some real $d$. Here $F$ is the geometric holomorphic map. Boundary limits
on the entire real segment, including $1$, and the Abel equation uniquely
determine the real continuation $A+d$. Its limit at $-\infty$ is zero
exactly when $d=2$. A uniformizer realizing this normalization exists.

## Route through the proof

1. [Contraction](KneserContraction.lean) gives convergence of the
   logarithmic orbit sum. [Linearization](KneserKoenigs.lean) identifies
   $\chi(z)$ with the limit of $L^n(\log^{\circ n} z-L)$.
2. [Divided differences](KneserLogSlope.lean) of the principal logarithm
   have negative imaginary part. Tracking the resulting clockwise turns
   proves [separation of the translated half-open cells](KneserCells.lean).
   [Continuation to the real sides](KneserRealSides.lean) and the
   [interior theorem](KneserInterior.lean) show that adjoining the sides
   and taking the interior gives exactly the union of the nonreal cells.
3. [Transfer between the tilings](KneserDevelopment.lean) gives the
   uniformizer. [Schwarz's lemma](KneserUpper.lean) forces an automorphism
   of the upper half-plane commuting with translation by $1$ to be a real
   translation. [Real continuation](KneserContinuation.lean) identifies
   the inverse.

This verifies the mathematical construction specified in §9. Comparing
that specification with Kneser's 1950 text remains a matter of historical
interpretation. The proof bypasses the entire inverse $P$ and the Jordan
separation argument in §9.1. The o-minimality and half-iterate results
are in the [original proof](../lean/PROOF.md).

## Rebuild and replay

From the repository root with the pinned dependencies, run

```sh
python scripts/check_extensions.py kneser --replay
```

The Windows check used Lean 4.35.0, the pinned Mathlib cache and direct
`lean -o` invocations in import order. The 80 release modules needed
by this proof matched [their recorded hashes](../lean/source-sha256.txt).
All 15 new modules rebuilt into a fresh directory with
`-DautoImplicit=false -DwarningAsError=true`.
The [audit](../../../scripts/AuditAdditions.lean) checked the closed
target and 183 new declarations, visiting 50,657 including dependencies.
The Lake command above also passed and produced an identical export.
Lake warns about importing Mathlib modules from files using the original
project's import syntax.

The [target](targets.txt) export was 344,089,373 bytes with SHA-256
`d420c6f0033783a1324803286d10fd187e82ec538bbac299efd700e239a54e2d`.
Its only axioms were `propext`, `Classical.choice` and `Quot.sound`.
The root command replays the default kernel. Two further checks were
run on the same bytes.

| Checker | Result |
| --- | --- |
| `leanchecker --from-export` | Lean's default kernel accepted the solution. |
| `lean4lean --import` | Checked 49,389 declarations. |
| `con-ron --verified --jobs=2` | Accepted 49,392 declarations. |
