# Effective sharp o-minimality of log-Noetherian exponential and Pfaffian structures

[Read the manuscript (PDF)](paper.pdf) · [Standalone LaTeX](paper.tex) · [Adversarial review](REVIEW.md) · [Example checks](checks/)

**Research draft, 18 December 2026.** This AI-assisted manuscript proposes a proof. It has received no independent peer review. A [Lean proof](../../SharpLN/MainTheorem.lean) establishes the LN exponential result of Theorem 1.2, including the fiber and modulus-uniform multiplicity estimates. The [proof guide](../../docs/SharpLN.md) explains the formal definitions and the changes to the argument. The Pfaffian claims remain unverified in Lean. No human byline has been assigned.

## What to read

- **Unrestricted exponentiation.** Theorem 1.2 gives the proposed effective sharp filtration of $\mathbb R_{\mathrm{LN},\exp}$ and sharp cell decomposition. Corollary 1.3 spells out the costs of quantified formulas. The component bound is $(D+2)^{E(F)}$, with $E$ primitive recursive. LN graphs enter at degree one with format controlled by Binyamini’s original LN data and arity. There is no dependence on annular modulus or on the Pfaffian conventions in (147)–(148).
- **Pfaffian extension.** Theorem 1.1 addresses [Binyamini’s Conjecture 4](https://arxiv.org/pdf/2405.16963v1#page=8) for analytic chains with base-definable rules on the indicated prefixes and a base-definable output. The theorem distinguishes existence of a sharp filtration from assigning original presentation costs. Sections 11.1–11.3 explain the missing permutations in (7), the unspecified domain in (147), and a second route using analytic continuation. Sections 11.5–11.6 show why some weaker readings fail.
- **Prior work.** Section 1.4 identifies earlier effective zero and component bounds, the proposed reduction to the LN base, and known sharp results for unrestricted exponentiation. Page 2 links to the main steps of the argument.

## Rebuild and run the examples

From this directory, run the following commands with Tectonic and Python 3.8 or later.

```sh
tectonic paper.tex
python -B checks/run_checks.py
```

The source contains its own bibliography and needs no external figures. The eight checks use only the Python standard library and require assertions to be enabled. They cover selected identities, examples and inequalities. They cannot establish the general theorems.

OpenAI’s Codex was used in the mathematical development, review and preparation of the manuscript. The repository’s software licenses do not confer a license on the manuscript.
