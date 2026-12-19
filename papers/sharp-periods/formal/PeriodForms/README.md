# Rational differential forms on an embedded pair

[`SharpPeriods.Forms.lists_verified`](Lists.lean) gives the paper’s
bounds for lists of forms with polynomial numerators and denominators
in ambient fiber coordinates. It also gives the format
$L_0^{\circ 509}(2^{20}+N)$. For separately specified coordinate
maps and coefficient graphs see [PeriodIntrinsic](../PeriodIntrinsic/README.md).

On a fiber, write the local forms as $p_i/q_i$. Wherever the
nonvanishing patches cover, the [ambient representative](Charts.lean)
is
$$
\frac{\sum_i q_i p_i}{\sum_i q_i^2}.
$$
The $q_i$ are real. Terms with $q_i=0$ contribute zero without
evaluating the corresponding rational form. Agreement is required
only on [tangent frames](Tangents.lean) along analytic germs into
the fiber. [Restricted agreement](Restricted.lean) persists under the
exterior derivative. [The relative identities](Pair.lean) give the
pairing on ordinary relative singular homology by Stokes’ theorem.

[Family.lean](Family.lean) imposes the differential identities and
closedness of the boundary at the slots used by the branch.
[Guard.lean](Guard.lean) and [Bounds.lean](Bounds.lean) control the
semialgebraic tests needed to evaluate the representatives.
