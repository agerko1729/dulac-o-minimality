# Review of the period manuscript

This record covers the fourth internal review and two subsequent reviews of Lemma 4.5. The claims in the paper remain proposed results. No external referee or proof assistant has verified the proof, and the literature search cannot establish priority.

## Fixed index in Lemma 4.5

For the construction specified in the paper the estimate is

$$
A_T=N+2+s(T)\le K(N)=L_{24}(2^{20}+N).
$$

The quantity bounded is the size of finite descriptions and graph costs, including integer magnitudes. The estimate gives no running time for computing a period. The index 24 is an upper bound. No minimality is claimed. The calculator and §4.7 now use this bound in both the format and the degree before rescaling. The rescaled degree and the direct elliptic estimate are unchanged.

Three AI readers examined the elementary estimates, the geometric construction of integral graphs and the construction of chains. Each returned to examine the corresponding parts of the first revision. Their common concern was how much work a single writing call concealed. Section 2.4 now bounds a stage that can scan an entire newly prepared list. Appendix B identifies the items in every writing call. Brackets in §4.6 always use the length at entry to the bracket. A fourth AI reader checked the revision with Appendix B. That revision specified when to charge a computed exponent and prohibited a new blowup in the last round of ramification.

| Procedure | Index |
| --- | ---: |
| Triangulation | 12 |
| Local alterations | 14 |
| Solution graph | 16 |
| Integral template | 19 |
| Assembly and addition of costs | 21 |
| Diagram chains | 23 |
| Complete template | 24 |

On one longest path, 13 compositions and 9 iterations add to the starting index 2. The diagram reduction uses previously built tables and preserves the connecting image from degree $k+1$ even where the top degree-$k$ chain is zero. The polar-coordinate estimate uses the norm of the collected polynomial coefficients. Free constants of a solution or branch do not enter real elimination.

For the change to the public bound, three further AI readers rechecked the three parts of Lemma 4.5. One also checked the new loop list and arithmetic. The revised proof charges the supplied integer $N$ from the start, retains end signs even if the elimination needs no root locator, and uses separate roots of the syntax trees for the graph and the convergence locus.

A second calculation retains a pair $(h,c)$ for each operation. A bracket increases $h$ by one and resets $c$ to two. A sequence takes the maximum of the depths and the sum of the counts. The complete template gives $(9,99)$. If writing has index $q$, the bound is $L_{q+9}^{\circ99}(2^{20}+N)$. The proof uses $q=2$ and even $q=14$ would suffice for the stated $K$. This calculation uses the same schedules and only changes how compositions are counted.

The [index checker](checks/check_index.py) reads §§2.4, 4.6 and Appendix B directly from the TeX. It checks the dependency order, all 54 indices, 47 bracketed calls, 139 writing calls with 360 listed items and the top bound. It checks the two calculations, the calculator index, and the positions of the earlier calls that prepare the loop bounds. With `--test-mutations` it rejected 518 single changes to the TeX in memory. These lowered each row index, removed each bracket, moved each bound to the loop call itself, omitted each listed item, changed each definition of $K$ or increased one entry in the second count. The program cannot determine whether a listed procedure implements the mathematical construction, whether a geometric hypothesis holds, or whether the primitive bounds are valid. These remain proof obligations in the manuscript.

## Earlier review and revisions

Four AI readers independently assessed the same source in the fourth round. Three returned to check specific revisions.

| Issue raised | Response in the draft |
| --- | --- |
| A section of a Gauss–Manin bundle may have no global differential form representative, even for a smooth projective fiber. | Theorem 1.1 separates the existence of the sharp filtration from the estimate for a specified presentation. Section 1.1 illustrates this on the projective line. Covers, diagrams, cocycles and branch cuts are charged. |
| The estimate using 16 preparatory operations and 4,096 batches depended on informal fixed counts. | The earlier revision gave a bounded maximum and estimates for groups of operations. The current §§2.4 and 4.6 and Appendix B give a direct size bound throughout. |
| A raw count of polynomials can conceal many quantified variables. | Section 4.7 charges the largest number of quantified real coordinates in a prenex formula. This can increase the final format and the exponent of the zero bound. |
| The treatment of annuli, rank and subsequences left a few conventions implicit. | Section 7 illustrates the two cuts and explains the infinite tail. Section 8 specifies the tangent spaces on which ranks are computed. Section 10 fixes which bases are open along the subsequence. |
| The introduction gave too little credit for earlier results and did not distinguish several notions of degree. | Section 1.2 compares the main claims with those results. Citations also appear at the relevant reductions and estimates. |

## Claims that still warrant close scrutiny

- **Lemma 4.5.** The fixed index 24 is a mathematical size estimate for the specified procedures. It has no verified implementation. The critical point is that a diagram reduction uses saved tables. Each new subdivision bound uses the current maps on a sample fiber. Treating these bounds as fixed from the outset could undercount.
- **Theorem 7.1.** One phase count can replace arbitrarily many annuli only after excluding lateral boundary points. Complexifying the two conjugate expressions with shared radial variables lowers the induction height from $2^s n$ to $2^{s-1}(2n-1)$.
- **Theorem 8.1.** Interior component bounds alone do not control projections of arbitrary differences of sets. Sections 9–10 project individual cells and pass to compact limits. Sharp cylindrical decomposition inside the reduct uses a separate [theorem of Binyamini, Novikov and Zak](https://arxiv.org/pdf/2209.10972v2#page=12).
- **Literature and scope.** The ambient proposition would imply the restricted Noetherian assertion in [Binyamini and Novikov, Conjecture 29](https://ems.press/content/book-chapter-files/33165#page=15). The paper treats the global connection case of their Q-function question. It leaves open the full [log-Noetherian Pfaffian conjecture](https://arxiv.org/pdf/2405.16963v1#page=8). A [December 2026 planar preprint](https://arxiv.org/abs/2612.22725v1) claims polynomial dependence on the degrees of the Hamiltonian and the differential form. The polynomial dependence in (1.3) is in the parameter and test degrees for fixed presentation size.

The readers found no counterexample within the stated scope. The earlier reservation about the fixed index motivated the separate review above.

The review also compared the shared arguments with the [companion manuscript](https://github.com/agerko1729/o-minimality/tree/ade139c338ec91cee69dcf8412bd0aa5afc3d408/papers/sharp-ln). Section 1.2 now identifies the common methods, including the oriented incidence count and its use on Noetherian chains. The period proof does not require the companion's claims on variable annuli or Pfaffian extensions.

## Computations

The [scripts](checks/) use integer or rational arithmetic. The zero-count script verifies seven inequalities in the proof of Theorem 7.1 and the induction height and final count. Another compares the seven Gauss–Manin derivative rows of a curve under two lifts of the parameter derivative at both cutoffs. It also checks 56 triangular examples attaining the rank-minus-one bound, the rescaling arithmetic and the symbolic formulas.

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
