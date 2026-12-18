# Review of the period manuscript

The proof is a proposed research result. The reviews below are internal AI readings. There has been no external peer review or formal verification. A literature search cannot establish priority.

## Does the second count give 12?

Yes. In the [previous draft](https://github.com/agerko1729/o-minimality/tree/3d7e885a1bae872bae79473d9acb3c68ce23285d/papers/sharp-periods), writing had index 2 and the final pair was $(9,99)$. At $t=2^{20}+N$, this gives $L_{11}^{\circ99}(t)\le L_{12}(t)$ because $99\le t$. The index 24 in that draft was sufficient but unnecessarily large.

## The new bound

Lemma 4.5 now gives

$$
 A_T=N+2+s(T)\le L_0^{\circ917504}(t)\le L_1(t).
$$

The proof uses a different construction. In the tables a unit means 4,096 iterations of $L_0$. Only lists of independent calls receive the same input throughout. They cost one call plus one unit for the entire output list. The final count is $2+\max(55,83)+138+1=224$ units. The smaller fixed-iteration bound works everywhere $K(N)$ occurs in the graph estimates. The [calculator](checks/period_bounds.py) offers both bounds. Neither is a period evaluation algorithm or an estimate of its running time.

### What the readers checked

Three AI readers independently examined the previous proof. Three independent readings of the revised source covered the following operations, in which later steps depend on earlier outputs.

- **Triangulation.** Project polynomial tests for the roots and their pairwise midpoints. Ties and signs are constant on each connected product used in lifting. The estimates count degrees and logarithmic coefficient norms on a branch before counting all branches. Flags are bounded by dimension.
- **Local alterations.** Bound the total degrees and the number of rounds before processing the divisions. In each chart path the number of variables has an independent bound. The degrees, number of entries and logarithmic coefficient norms can grow by bounded powers along the path. Generator choices on different charts contribute to branching.
- **Diagram cycles.** For each sample fiber, bound the complexity of individual simplex maps by words in continuous operations. Affine precompositions may initially have arbitrary stochastic columns. A closed condition permits straight homotopies in the finite complex. Compactness gives one radius before any table is built. Actual rational affine maps then admit a finite list, and the number of arithmetic operations on the coefficient vectors has a bound independent of coefficient magnitudes. The reduction keeps the connecting image from degree $k+1$.

The final revision explicitly truncates polynomials whose fiber degree drops, distinguishes intrinsic dimensions from the number of vertex coordinates, and specifies which minors are discarded in a branch calculation. It gives the induction for the lengths of simplex maps, allows every compatible vertex tuple when proving compactness, and keeps the old chain available for both transport corrections. For comparison with earlier parametrized triangulation algorithms see [Banerjee and Basu, §3.2.3](https://arxiv.org/pdf/2407.13586v2#page=21).

### Scope of the lower bound

The construction sums budgets over a common cylindrical partition of the original coefficient coordinates. Tests encoded by the cardinalities of zero-dimensional nodes force every ordering to have at least $2^{2^{n-2}}$ cells for some templates of size polynomial in $n$. The proof adapts the iteration method of [Brown and Davenport](https://doi.org/10.1145/1277548.1277557). This excludes index zero for the specified budget. It gives no lower bound for optimal descriptions of the period graphs.

### What the checker verifies

The [index checker](checks/check_index.py) reads the 36 operation rows in the TeX. It checks 140 call sites counting both alternatives, 19 bracketed lists, 72 writing calls with 188 items, the preceding calls that prepare the lists and the two forms of the bound. Its mutation test rejects 268 individual errors. It does not check the proofs of the seven direct bounds or show that the operations construct the asserted graphs. Those questions require the arguments in the paper.

## Earlier review and revisions

Four AI readers independently assessed the same source in the fourth round. Three returned to check specific revisions.

| Issue raised | Response in the draft |
| --- | --- |
| A section of a Gauss–Manin bundle may have no global differential form representative, even for a smooth projective fiber. | Theorem 1.1 separates the existence of the sharp filtration from the estimate for a specified presentation. Section 1.1 illustrates this on the projective line. Covers, diagrams, cocycles and branch cuts are charged. |
| The estimate using 16 preparatory operations and 4,096 batches depended on informal fixed counts. | The earlier revision gave a bounded maximum and estimates for groups of operations. The current §§2.4 and 4.6 and Appendices B–C give a direct size bound throughout. |
| A raw count of polynomials can conceal many quantified variables. | Section 4.7 charges the largest number of quantified real coordinates in a prenex formula. This can increase the final format and the exponent of the zero bound. |
| The treatment of annuli, rank and subsequences left a few conventions implicit. | Section 7 illustrates the two cuts and explains the infinite tail. Section 8 specifies the tangent spaces on which ranks are computed. Section 10 fixes which bases are open along the subsequence. |
| The introduction gave too little credit for earlier results and did not distinguish several notions of degree. | Section 1.2 compares the main claims with those results. Citations also appear at the relevant reductions and estimates. |

## Claims that still warrant close scrutiny

- **Lemma 4.5.** The construction has no verified implementation. The crucial step for a diagram is showing that every new simplex map needed for a reduction lies in the families used to choose the radius on that sample fiber.
- **Theorem 7.1.** One phase count can replace arbitrarily many annuli only after excluding lateral boundary points. Complexifying the two conjugate expressions with shared radial variables lowers the induction height from $2^s n$ to $2^{s-1}(2n-1)$.
- **Theorem 8.1.** Interior component bounds alone do not control projections of arbitrary differences of sets. Sections 9–10 project individual cells and pass to compact limits. Sharp cylindrical decomposition inside the reduct uses a separate [theorem of Binyamini, Novikov and Zak](https://arxiv.org/pdf/2209.10972v2#page=12).
- **Literature and scope.** The ambient proposition would imply the restricted Noetherian assertion in [Binyamini and Novikov, Conjecture 29](https://ems.press/content/book-chapter-files/33165#page=15). The paper treats the global connection case of their Q-function question. It leaves open the full [log-Noetherian Pfaffian conjecture](https://arxiv.org/pdf/2405.16963v1#page=8). A [December 2026 planar preprint](https://arxiv.org/abs/2612.22725v1) claims polynomial dependence on the degrees of the Hamiltonian and the differential form. The polynomial dependence in (1.3) is in the parameter and test degrees for fixed presentation size.

The readers found no counterexample within the stated scope. The earlier reservation about the fixed index motivated the separate review above.

The review also compared the shared arguments with the [companion manuscript](https://github.com/agerko1729/o-minimality/tree/ade139c338ec91cee69dcf8412bd0aa5afc3d408/papers/sharp-ln). Section 1.2 now identifies the common methods, including the oriented incidence count and its use on Noetherian chains. The period proof does not require the companion's claims on variable annuli or Pfaffian extensions.

## Computations

The [scripts](checks/) use integer or rational arithmetic. The zero-count script verifies seven inequalities in the proof of Theorem 7.1 and the induction height and final count. Another compares the seven Gauss–Manin derivative rows of a curve under two lifts of the parameter derivative at both cutoffs. It also checks 56 triangular examples attaining the rank-minus-one bound, the rescaling arithmetic, the two symbolic bounds and the cylindrical example with two to five slots.

### Surface test for the character quotient (4.3)

The [surface script](checks/check_surface.js) uses $P_0=1-x^2-y^2$ and $Q=2+x^8+y^8$. Write $E$ for the coefficient matrix imposing $b\cdot\nabla P_i=c_iP_i$ for both polynomials. Let $D$ represent $2\operatorname{div} b-c_0-c_1$. Stack the two matrices vertically. The boundary dimension is the excess of the stack rank over the rank of $E$.

| Polynomial cutoff | Rank of $E$ | Stack rank | Boundary dimension | Quotient dimension |
| ---: | ---: | ---: | ---: | ---: |
| 51 | 3,315 | 4,628 | 1,313 | 65 |
| 101 | 11,565 | 16,753 | 5,188 | 65 |

The script computes lower bounds on the rational ranks by working modulo 10007. The first matrix has full row rank. For the stack, put $G=P_0Q$. Each polynomial $r$ of degree at most $t-8$ gives a kernel vector by

$$
b_1\,dy-b_2\,dx=G\,dr+\tfrac12 r\,dG.
$$

The resulting vector is tangent to both branch curves and determines the two quotients $c_i$. Dividing the displayed identity by $y_0y_1$ on the cover gives the exact form $d(r y_0y_1)$. The map from $r$ is injective since $r^2G$ is nonconstant for every nonzero $r$. This yields the matching upper bound. The monomials through degree 51 added to the $D$ block span the quotient at both cutoffs, so the inclusion gives an isomorphism.

There is an independent check. The two projective curves are smooth and meet transversely at 16 points, all affine. Their respective affine Euler characteristics are $0$ and $-48$. The character taking both flips to $-1$ has rank one over the complement and zero stalks on the branch curves. Its compactly supported Euler characteristic is therefore $1-0-(-48)+16=65$. Duality gives the same ordinary Euler characteristic. The splitting of the direct image of the structure sheaf into the trivial bundle and negative twists gives connectedness of both the projective surface and its divisor at infinity, and vanishing of the first structure-sheaf cohomology of the surface. By Hodge decomposition and Gysin the character has no first cohomology on the affine surface. Connectedness excludes degree zero and affineness excludes degrees above two. Thus the degree-two character space has dimension 65.
