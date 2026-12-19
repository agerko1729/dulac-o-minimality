# Rational differential equations and period graphs

The theorems in [PeriodGeometry](../PeriodGeometry.lean) turn regular
singular differential equations into graph bounds in the period
filtration Ψ. They apply simultaneously to all differentiable real
horizontal sections, including sections on disconnected open sets.
The input includes a semialgebraic restriction, a regular rational
change of parameters and a rational linear pairing. Both real and
imaginary parts of the output appear in the graph.

## Two boundary criteria

* [Principal.graph_cost](ProjectivePeriod.lean) starts with a flat
  rational system on a principal open set. It takes a finite
  [projective logarithmic extension](LogarithmicCover.lean) in
  the original function field, with [residue identities](ResidueSheets.lean).
  The identities specify split rational annihilators and commutation
  modulo pairs of boundary parameters.
* [Atlas.graph_of_fuchs](ValuativePeriod.lean) starts with a
  [compact projective alteration](../PeriodAlteration/Atlas.lean).
  At each marked prime, each standard row must satisfy a scalar
  [Fuchs relation](FuchsTest.lean) in the transverse Euler derivative.
  The polynomial has rational linear factors, and the error is the
  parameter times a regular combination of earlier derivatives.
  The intermediate `Atlas.tame_cover` also accepts a finite full
  lattice preserved by that one derivative, with a split rational
  annihilator on the special fiber.

Both criteria give one scale J for the system and the fixed input
dimensions, degrees and sign budget. The [format and degree
functions](RecursiveCost.lean) of J are primitive recursive.
The existence proofs use compactness and give no primitive recursive
bound on J in terms of integer input data.

## Steps in the proof

| Question | Main modules |
| --- | --- |
| How is the valuation ring constructed? | [DiscRing](DiscRing.lean), [AxisPrime](AxisPrime.lean), [AxisPlace](AxisPlace.lean) |
| Why do words of length at most rank minus one suffice? | [Saturation](Saturation.lean), [LocalLattice](LocalLattice.lean) |
| How do height-one lattices yield rational logarithmic gauges? | [HeightOne](HeightOne.lean), [Duality](Duality.lean), [Hull](Hull.lean), [LocalFrame](LocalFrame.lean) |
| Why does one transverse derivative control all directions? | [CommonLattice](CommonLattice.lean), [MatrixLattice](MatrixLattice.lean), [AxisEuler](AxisEuler.lean) |
| How are actual fundamental solutions and monodromy obtained? | [Picard](Picard.lean), [Fundamental](Fundamental.lean), [Indicial](Indicial.lean), [MovingLoop](MovingLoop.lean) |
| How are monodromy and poles removed? | [MatrixLog](MatrixLog.lean), [Growth](Growth.lean), [Removable](Removable.lean), [Regularize](Regularize.lean) |
| Where are the graph bounds proved? | [Sector](Sector.lean), [LocalCost](LocalCost.lean), [Incidence](Incidence.lean), [UniformCost](UniformCost.lean) |

On compact regular interior sets,
[Interior.Rational.compact_cost](InteriorRational.lean) works even
without flatness. The [real extension argument](RealExtension.lean)
uses the existing real solution and solves successive ordinary equations.

## Arithmetic input

[NilModel](NilModel.lean) records nilpotence of coordinate derivatives
in reductions of a finitely generated differential ring. The
[prime power formula](FrobeniusRule.lean), [chain rule](PrimeChain.lean)
and [pullback theorem](PullPrime.lean) transport nilpotence to an
Euler direction in a model where the scalar derivation equals its
prime iterate. These results alone do not verify the boundary criteria
for any particular period family.
