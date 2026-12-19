# From nilpotent curvature to logarithmic period charts

Import `PeriodKatz`. The hypotheses are a nonzero polynomial denominator, a flat rational system on its principal open, and an arithmetic model of coordinate curvature nilpotence as defined in `PeriodGeometry.NilModel`.

## Main theorems

All names below are in `SharpPeriods`.

- `AlgebraicChart.Affine.Disc.Projection.fuchs_bound` produces a transverse scalar equation for each standard row. Its order is at most the rank and its indicial roots are rational.
- `AlgebraicChart.Affine.Model.quasi_of_nil` proves quasi-unipotence of the actual transverse monodromy on every locally dominant rational model mapping into the principal open. `circles_of_nil` supplies the circle criterion used in chart estimates.
- `Alteration.Projective.Window.dominates` verifies local dominance for the projective windows. `AlgebraicChart.Affine.Dominant.cut` preserves it on open restrictions.
- `Horizontal.Principal.cover_of_nil` supplies logarithmic charts covering the whole principal open. `Horizontal.Principal.graph_of_nil` bounds the graph of a rational pairing with any real horizontal section pulled back along an input map. The scale is uniform for fixed system and input bounds. Its existence here is qualitative.

## Arithmetic proof

`NilPull`, `Periodic` and `NilChart` transport the curvature from the affine coordinates to a transverse Euler derivation on a smooth chart. The characteristic-`p` scalar derivation equals its own `p`th iterate. The differential subrings used in reduction are finitely generated over the integers.

`CompanionSpread` transports nilpotence through a cyclic row equation. `PuncturedModel` contracts divisibility by large primes from the localization off the marked parameter. `Slope` and `NoSlope` rule out a positive pole slope by tracking the leading terms of the iterated companion operator.

`ResidualPacket` specializes the residue equation and proves that Frobenius fixes its eigenvalues in every sufficiently large prime characteristic. `PeriodSplit.Rational` supplies the rationality criterion. `NilRegular` converts the split residue polynomial into a bounded-order Fuchs relation. `DominantAction` and `Theorem` connect these relations to the analytic charts and graph theorem.

The construction of arithmetic models for the volume system is in `PeriodNil.GKZ`.
