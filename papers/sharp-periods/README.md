# Effective sharp o-minimality of algebraic period functions

[Read the paper (PDF)](paper.pdf) · [LaTeX source](paper.tex) · [Review and verification record](REVIEW.md)

This research draft addresses [Dmitry Novikov’s question about periods](https://ims.nus.edu.sg/wp-content/uploads/2025/11/2025_6-Model-Theory-Scientific-Report-v2.pdf#page=44). It proposes an effectively sharp filtration for the real field expanded by **single-valued algebraic period branches on semialgebraic domains**. The period paper has had internal AI reviews and example checks. External peer review is pending.

The [Lean supplement](formal/README.md) proves sharp cell decomposition in the polydisc and Legendre languages, a stronger bound in Proposition 2.3 and the cylindrical partition lower bound. It proves graph and zero bounds for transported zero-forms and exact relative one-forms with a supplied primitive, as well as a uniform sharp bound for integrals of univariate polynomials over quantified semialgebraic families.

The [verification record](../../docs/SharpPeriods.md) gives the latest results and open steps. Lean proves a global graph theorem for the universal weighted volume in one variable, including degree drops and colliding roots. In arbitrary dimension it constructs flat integer equations, proves their Euler and exchange identities and establishes nilpotence modulo odd primes. Seventeen iterations of $L_0$ suffice for the dimensions, degrees and coefficients of the equations. New results cover projective alterations, regular singular equations and pairings on supplied triangulations. Theorem 1.1 for general algebraic periods remains open in Lean.

## Reading the paper

The [companion log-Noetherian manuscript](https://github.com/agerko1729/o-minimality/tree/ade139c338ec91cee69dcf8412bd0aa5afc3d408/papers/sharp-ln) treats a broader class of differential systems. Section 1.2 explains which arguments the papers share. This paper gives the proofs it needs and derives costs from the original period data.

- **Theorem 1.1 and §1.1** specify the data, including a de Rham representative, the coefficient map and all branch cuts. Singular pairs require a smooth diagram realizing the pairing and its transport.
- **§1.2** compares earlier results, including the different degrees in planar Abelian-integral bounds. **Proposition 2.3** gives a small direct estimate for a Legendre period.
- **§§3–4** derive graph costs from the input. Lemma 4.5 gives $A_T \le L_0^{\circ 917504}(t) \le L_1(t)$, where $t=2^{20}+N$. Index one is least for the specified sum over a common cylindrical partition of the whole slot space. The optimal cost of the graph remains open. The tables in §§2.4 and 4.6 add fixed numbers of iterations. Appendix B bounds the dependent constructions, and Appendix C lists the outputs and inputs of the independent calls. Section 4.7 gives the degree before and after rescaling and treats quantified branch domains.
- **Theorems 7.1 and 8.1** give the analytic zero estimate and the passage to arbitrary formulas. The proof of Theorem 8.1 ends in §10. Appendix A handles finite diagrams.

## Rebuild and check

From this directory, run the following command three times. The references and the figure are in the source.

```sh
pdflatex -no-shell-escape -halt-on-error paper.tex
```

The checks use Python 3.8+ and Node.js 18+ with no external packages.

```sh
python checks/check_index.py --all --test-mutations
python checks/check_constants.py
python checks/check_new.py
node checks/check_surface.js
python checks/period_bounds.py template 6 2 2 1
python checks/period_bounds.py template 6 2 2 1 --elementary
python checks/period_bounds.py elliptic 5
python checks/period_bounds.py affine 1 2 3 1 1 20 2 7
python checks/period_bounds.py quantified 8 4 2 3 3
```

`check_index.py` reads `paper.tex` and cross-checks the public index against the calculator. It adds the unit counts for successive operations, takes the maximum for alternatives and matches all 19 independent lists to earlier calls in Appendix C. `--test-mutations` tries 268 deliberate errors in memory and verifies that each is rejected. Coverage of the geometric procedures and the size bounds on the elementary operations require the mathematical argument.

## Calculate a bound

Use `python checks/period_bounds.py template N D a b` for the size and sign budget in §1.1, with `a` real coefficient slots and `b` real parameter coordinates. For a prenex semialgebraic description, use `quantified N D0 a b r`. Count distinct polynomials after the renaming in §4.7. Use the largest number of bound variables in any one prefix for `r`.

For a rational coefficient map, use `affine h L dx b k skeleton dt domain`. Here `h` includes all real fiber and auxiliary graph coordinates, `L` counts real polynomial occurrences of degree at most `dx`, `k` is the form degree and `skeleton` is the placeholder size. These occurrences must supply all slots. The slot numerators and denominators have degrees at most `dt`. The sum of one plus the degree over distinct domain and subdivision tests is `domain`.

The calculator prints $K(N)=L_1(2^{20}+N)$ symbolically. Add `--elementary` after `template`, `affine` or `quantified` to use exactly 917,504 iterations of $L_0$ instead. This option changes both the format and the degree before rescaling. It does not evaluate periods, compute the zero-count exponent or carry out the geometric construction. For `elliptic 5` the direct bound on format and degree is `(259, 50)`.
