# A uniform sharp expansion criterion

[The closed theorem](../Uniform.lean) is
`SharpLN.Uniform.criterion_verified : SharpLN.Uniform.Claims`.
The concrete bounds and theorems in [Criterion.lean](Criterion.lean)
are usable without unpacking the existential statement.

Fix a monotone format bound $U$ for the primitive walls and the
tables of the original generators. Let $H$ be a monotone degree
exponent for the source, walls and input tables. Put

$$
K(F)=\operatorname{stageFormat}(U,F),\qquad
E(F)=\operatorname{stageRate}(K(F),H(K(F))).
$$

The two-variable function `stageRate` is monotone in both arguments
and primitive recursive. It is the same for all format bounds.
The function $K$ is monotone, dominates the identity and is primitive
recursive if $U$ is. Neither construction depends on $H$, the
blocks or the original generators. For primitive recursive $H$
the resulting function $E$ is also primitive recursive.

## Consequences

All theorem names here are in `SharpLN.Uniform`.

- `covers_of_walls` bounds simultaneous compact covers by $(K,E)$.
  This uses only the source and wall hypotheses.
- `table_of_walls` turns an arbitrary cost derivation of format $F$
  and degree $D$ in the expanded filtration into a compact table
  of format $K(F)$ and degree at most $(D+2)^{E(F)}$.
- `cells_of_walls` gives at most $(N+D+2)^{E(F)}$ compatible
  cylindrical cells for $N>0$ inputs. Each cell has format $K(F)$
  and degree at most $(D+2)^{E(F)}$.
- `sharp_of_walls` also records exact charges, conservativity,
  the arity bound and the two degree-zero truth values. It uses
  $E\ge K$ as the single bound required by `Extension.Sharp`.

## Construction

[Scale](Scale.lean) proves that one step of the existing compact
degree estimate fits in the larger base at the next format. The
format schedule uses only $U$. [Covers](Covers.lean) runs the
induction with the original compact pieces, wall arrays and
compression transfer. [Selection](Selection.lean) recovers each
continuous wall as a component selection of a single input.
[Cells](Cells.lean) separates the count and degree bases throughout
the recursive stack refinement.

[Format](Format.lean) and [Queries](Queries.lean) track the Boolean
and quantifier budget. The first coordinate of that budget is
independent of its second. Selection makes one further query
at twice the table format plus two. The final $K$ includes this
query at the last format of the cell induction.

The criterion takes the source-component, primitive-wall and
generator-table bounds as inputs. Establishing these hypotheses
for an extension and iterating across extensions are separate steps.
