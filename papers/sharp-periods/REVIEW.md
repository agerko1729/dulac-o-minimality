# Review of the period manuscript

The fourth internal round on 18 December 2026 used four fresh AI readers. They assessed the same manuscript independently. Three returned to check specific revisions. The claims in the paper remain proposed results. No external referee or proof assistant has verified the proof, and the literature search cannot establish priority.

## What changed

| Issue raised | Response in the draft |
| --- | --- |
| A section of a Gauss–Manin bundle may have no global differential form representative, even for a smooth projective fiber. | Theorem 1.1 separates the existence of the sharp filtration from the estimate for a specified presentation. Section 1.1 illustrates this on the projective line. Covers, diagrams, cocycles and branch cuts are charged. |
| The estimate using 16 preparatory operations and 4,096 batches depended on informal fixed counts. | Section 4.6 replaces them with a composition inequality, a schedule for lists and higher allowances for the intermediate procedures. It also proves primitive recursiveness separately by a bounded maximum. |
| A raw count of polynomials can conceal many quantified variables. | Section 4.7 charges the largest number of quantified real coordinates in a prenex formula. This can increase the final format and the exponent of the zero bound. |
| The treatment of annuli, rank and subsequences left a few conventions implicit. | Section 7 illustrates the two cuts and explains the infinite tail. Section 8 specifies the tangent spaces on which ranks are computed. Section 10 fixes which bases are open along the subsequence. |
| The introduction gave too little credit for earlier results and did not distinguish several notions of degree. | Section 1.2 compares the main claims with those results. Citations also appear at the relevant reductions and estimates. |

## Claims that still warrant close scrutiny

- **Lemma 4.5.** The fixed index 64 is a mathematical size estimate for the specified procedures. It has no verified implementation. The critical point is that a diagram reduction uses saved tables. Each new subdivision bound uses the current maps on a sample fiber. Treating these bounds as fixed from the outset could undercount.
- **Theorem 7.1.** One phase count can replace arbitrarily many annuli only after excluding lateral boundary points. Complexifying the two conjugate expressions with shared radial variables lowers the induction height from $2^s n$ to $2^{s-1}(2n-1)$.
- **Theorem 8.1.** Interior component bounds alone do not control projections of arbitrary differences of sets. Sections 9–10 project individual cells and pass to compact limits. Sharp cylindrical decomposition inside the reduct uses a separate [theorem of Binyamini, Novikov and Zak](https://arxiv.org/pdf/2209.10972v2#page=12).
- **Literature and scope.** The ambient proposition would imply the restricted Noetherian assertion in [Binyamini and Novikov, Conjecture 29](https://ems.press/content/book-chapter-files/33165#page=15). The paper treats the global connection case of their Q-function question. It leaves open the full [log-Noetherian Pfaffian conjecture](https://arxiv.org/pdf/2405.16963v1#page=8). A [December 2026 planar preprint](https://arxiv.org/abs/2612.22725v1) claims polynomial dependence on the degrees of the Hamiltonian and the differential form. The polynomial dependence in (1.3) is in the parameter and test degrees for fixed presentation size.

The readers found no counterexample within the stated scope. Their most persistent reservation concerns the numerical accounting below the fixed index. The checks below do not certify it.

The review also compared the shared arguments with the [companion manuscript](https://github.com/agerko1729/o-minimality/tree/ade139c338ec91cee69dcf8412bd0aa5afc3d408/papers/sharp-ln). Section 1.2 now identifies the common methods, including the oriented incidence count and its use on Noetherian chains. The period proof does not require the companion's claims on variable annuli or Pfaffian extensions.

## Computations

The [scripts](checks/) use integer or rational arithmetic. The first verifies seven inequalities in the proof of Theorem 7.1 and the induction height and final count. Another compares the seven Gauss–Manin derivative rows of a curve under two lifts of the parameter derivative at both cutoffs. It also checks 56 triangular examples attaining the rank-minus-one bound, the rescaling arithmetic and the symbolic formulas.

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

