# Three rounds of manuscript review

The two original manuscripts were read separately before the merger.
They used the same counting and o-minimality input. The merged paper
proves this part once, then separates the individual analytic argument
(§§3–4) from the family argument (§§5–7). A reader interested only
in families can go from §2 straight to §5.

Each of the three rounds below covered the entire merged manuscript,
including the examples, the appendix and the source attributions.
Reviewers worked from the same fixed LaTeX snapshot within a round.
They looked for counterexamples, assumptions introduced midway through
a proof, and places where a first-time reader could reasonably infer
a stronger result. Each new round examined the revisions and repeated
the checks on the retained text. All three were internal AI-assisted
reviews using OpenAI Codex. No independent human peer review is claimed.

## Round 1

The most substantial repair concerned the number of charts needed in
§8.2. Cutting only at interior boundary crossings can leave the first
or last **closed** piece outside every one of the open chart rectangles.
The incidence at a passage endpoint counts too. In the revised proof
we take a short interval around every boundary hit, one-sided at either
end, and use a chart containing that hit. On the remaining intervals
chart membership is constant. At most `M` hits give at most `2M+1`
pieces, including the case of no hits. We also move the sections into
the covered neighborhood before omitting exceptional leaves and
requiring a passage for every remaining inlet point.

Other changes concerned the exact domain of analytic function
evaluation, the quantifiers in the coefficient and section variables,
and the difference between a first hit and a later visit. Unrestricted
sine or an arbitrarily oscillating cut on an inlet would violate
o-minimality. The paper now specifies compact boxes and joint
definability, explains why a regular passage cannot revisit a point
in the chosen neighborhood, and
gives the oscillating-domain counterexample. The moving-saddle example
comes before the main results.

## Round 2

We rechecked the two scalar substitutions for both directions of
travel, vanishing or nonzero logarithmic residue, even and odd pole
orders, and unbounded clock ratios. We checked the uniform cut bounds
against tangencies, vanishing velocity components, marks at endpoints
and closed periodic returns. We also checked the projection and
complement arguments with different kernels in one system and with
parameters fixed in arbitrary coordinate positions.

Three explanations changed materially.

- The time of a nearby passage exceeds the sum of the two fixed times
  used to move the sections. Otherwise the two disjoint end arcs
  would intersect by uniqueness. This gives a middle segment whose
  location can be controlled in the quadrant chart.
- After resolution, the continuous first integral rules out a
  transverse exceptional branch or an attracting or repelling
  singularity. Its zero level has empty interior. The proof works
  without a bound on the projected speed.
- One interchange of the two chord endpoints reverses the chord.
  Two interchanges advance both arguments by a period. The appendix
  now derives the winding estimate and explains the trimming of the
  Jordan connector.

We specified that restrictions of section boxes must be definable in
the **same** expansion. The appendix distinguishes the endpoint and
code constructions of that expansion and states the remaining
resolution hypothesis.

## Round 3

We compared the numbered inputs to the pinned Hilbert16 exposition
and the public OpenAI preprint, checked the smooth criterion in
Wilkie's survey and the statement of planar resolution in Ilyashenko,
and compared the quantifiers and physical hypotheses with the formal
statements.

| Challenge | Revision |
| --- | --- |
| An analytic outlet entering the sector can be tangent at its base point. | Require both section parametrizations to be regular and transverse through their base points. Specify the neighborhood for each family and both directions of the restricted orbit equivalence. |
| A singleton test point is not open in its leaf. | State that the leaf intersection is open in the **test set**. Establish joint definability of component membership before quantifying the trial tuple. |
| On a circle the nearest-point chord and radius can be parallel. | Use the strict positive dot-product estimate, which allows angle zero. The bound on the lifted angles is unchanged. |
| The chart giving a first integral need not be the sector chart giving the positive passage. | Choose a corner of the oriented sector model inside the covered neighborhood and the full saddle chart. |
| Arbitrary initial-value problems with unbounded parameters can encode global sine. | Restrict the mixed-system claim to the prescribed endpoint models and identify the source for that formulation. |
| A broad statement about “the Lean proof” could hide an extra premise or a quantifier in the wrong place. | Give `physical_maps` in first-order semantics, identify the full language with geometric definability, and separate the formal resolution hypothesis from the two main theorems. |

We added references to earlier work on Dulac maps, incompatible
expansions, alternating crossings and chords. The source record
distinguishes the public preprint, the exposition and the earlier
formalization. The question attribution to Dmitry Novikov appears
in the abstract and introduction.

## Outcome and limits

The reviews found no outstanding counterexample to either main result
under its stated hypotheses. We checked the final changes and
bibliography, typeset the paper, inspected all 23 pages, and checked
cross-references and source paths. The reviews do not independently
re-prove the external literature. The general analytic topological
saddle still uses planar resolution. See the [proof guide](Proofs.md)
and [verification record](Verification.md) for the separate scope of
the Lean checks.

## Reviewed versions

The SHA-256 values identify the LaTeX inputs to the three rounds and
the two published files. Only the final merged article is distributed.

| File | SHA-256 |
| --- | --- |
| Round 1 input | `66c1b0a27721f5fb46d9320d756290264b1e1122dfe16bf3f8bb9fe5f63ab87d` |
| Round 2 input | `fcd1b71ab493fef398da6c6491dc724ac2a3176673d6388edf3e6f77ff24c5dd` |
| Round 3 input | `65d47e022867ef4d9ba56819dfaaae281365daa8f07b08467c7522b1424d48c1` |
| [Final LaTeX](../papers/dulac/paper.tex) | `c0fd9ad628a421bd6eeb543935d09be23dd02686a903f722c35bc30101ffa51e` |
| [Final PDF](../papers/dulac/paper.pdf) | `c0a35e837444ff04a09748036f73efa0a90da51ec3d6d06d81c738540fa51460` |
