# Filling singular boundaries in semialgebraic spaces

The entry point is `SharpPeriods.Filling.filling_verified`. Let
$X$ embed topologically in $\mathbb R^m$ with semialgebraic image.
Fix a finite list $S$ of continuous semialgebraic singular
$n$-simplices in $X$. There is one finite list $T$ of
semialgebraic $(n+1)$-simplices such that every complex chain
supported in $S$ which is an ordinary singular boundary has a
filling supported in $T$. The coefficients are unrestricted. The
hypothesized ordinary filling needs no semialgebraic description.

If $m,n\le M$ and $D$ bounds the input list size and the sign
descriptions of the image of $X$ and each simplex graph, then
`bounded_fillers` bounds $|T|$ and each output graph by

$$
 (2^{20}+M+1+D)^{(L_0^{\circ 8}(2^{20}+M+1))^{200(M+2)}} .
$$

This is polynomial in $D$ at fixed $M$. For
$t\ge L_0^{\circ 12}(2^{20}+M+1)$ and $D\le t$ the bound is
at most $L_0(t)$. The finer `fillers_slots` adds
$64m+133n+192$ to the exponent index of an existing elementary
budget. In `fiber_fillers` the locus is an arbitrary embedded
semialgebraic family. Specializing its base point does not
increase the graph degree. The parameter dimension does not
enter the exponent.

## Why the subdivision bound is uniform

1. Triangulate the target with the compact trace of the input
   as a label. The barycentric core contains this trace and
   induces an isomorphism on ordinary singular homology.
   Arbitrary open and unbounded semialgebraic sets are allowed.
2. Pull back each closed target face through the input simplices
   composed with the terms of one barycentric subdivision.
   Triangulate the standard simplex compatibly with all these
   closed sets and its own boundary faces.
3. Fill the oriented boundary of each source face in its finite
   simplicial model, starting at dimension zero. These
   parametrizations determine a chain transformation. In the
   barycentric subdivision all terms obtained by deleting
   vertex $i>0$ cancel for each $i$ separately. Only deletion
   of the first vertex contributes to the boundary. Thus the
   transformations in successive dimensions need agree along
   just one face. A coning homotopy compares the result with
   the original chain.
4. Every new term is contained in a single closed target
   simplex. Round its vertices, straighten and cone the
   difference inside that face. The remaining bounding cycle
   is finite and has a finite simplicial filling. Restricting
   calculations to the coordinates of each occupied face bounds
   the number of variables in every projection independently
   of the number of vertices.
5. Take the union of the supports of fillings of a basis of
   the space of boundaries supported in $S$. Its dimension
   is at most $|S|$.

## Scope

The theorem controls chain support and graph complexity for
ordinary singular homology with complex coefficients. It does
not bound coefficient sizes or give a decision procedure for
whether an input cycle bounds. The theorem uses
`PeriodElementary.Hardt` for the two triangulations and
`PeriodCycles` for the comparison with finite chains.
