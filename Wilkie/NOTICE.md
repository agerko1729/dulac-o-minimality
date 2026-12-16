# Acknowledgement and notice of changes

The 234 Lean files in this directory adapt work by **Artem Chernikov** in
[*A transexponential o-minimal structure*](https://github.com/archernikov/abel-formalization/tree/e5c3d233c4bd4220ec3b8e52a05ff6e42c2ef3a3),
revision `e5c3d233c4bd4220ec3b8e52a05ff6e42c2ef3a3`. The
[Apache License, Version 2.0](LICENSE) applies to this directory and
the [assembly of the complement theorem](../Wilkie.lean). Each adapted
file carries a notice. The [file map](FILES.md) links each file to its
source and identifies declarations taken from additional files.

Chernikov's [formalization record](https://github.com/archernikov/abel-formalization/blob/e5c3d233c4bd4220ec3b8e52a05ff6e42c2ef3a3/formalization.yaml)
describes the original mathematical project, his working manuscript and
the contributions of ChatGPT 6 Astra and Codex agents using
`gpt-6-astra` and `gpt-5.6-sol`. The upstream project also documents
[Reid Barton's earlier Lean 3 o-minimality infrastructure](https://github.com/rwbarton/lean-omin/tree/fd733c6d95ef6f4743aae97de5e15df79877c00e).
This adaptation takes no code from that Lean 3 library.

## What changed

The Abel project proves a complement theorem in the course of proving
o-minimality for an expansion by a particular Abel function. Here we
extract the complement proof and its dependencies. We generalize the
hypotheses tied to that function to a smooth family closed under the
required algebraic, geometric and differentiation operations. The
application supplies uniform bounds on fibre components.

The proof retains the covers used later to define connected components
and obtain differentiable selections. It uses the critical-value result
in [Wilkie27CriticalValues](Wilkie27CriticalValues.lean) and the
Charbonnel and Maxwell arguments for the needed projection steps.
The original Abel application, its estimates and unused alternative
proofs are omitted. Some filenames reflect their origin in that project.

We changed namespaces and imports from `AbelFormalization` to
`Wilkie`, reorganized some declarations and adapted the code to
Lean 4.35.0 and the pinned Mathlib from Lean 4.34.0-rc2. The
[Dulac application](../DulacOmin/Geometric.lean) verifies the
hypotheses of the general result.

## Mathematical sources

- A. J. Wilkie, [*A theorem of the complement and some new o-minimal structures*](https://doi.org/10.1007/s000290050052). His [ICM survey, p. 634](https://ems.press/content/book-chapter-files/27125?nt=1) states the smooth criterion used in the paper.
- Jean-Yves Charbonnel, [*Sur certains sous-ensembles de l'espace euclidien*](https://www.numdam.org/articles/10.5802/aif.1270/), and Steve Maxwell, [*A general model completeness result for expansions of the real ordered field*](https://doi.org/10.1016/S0168-0072(98)00012-8). Their results on families of sets, projections and closures underlie the adapted proof.
- Tamara Servi, [*On the First Order Theory of Real Exponentiation*, Chapter 3](https://ricerca.sns.it/retrieve/e3aacdfd-ef33-4c98-e053-3705fe0acb7e/Servi_Tamara.pdf), and Alessandro Berarducci and Tamara Servi, [*An effective version of Wilkie’s theorem of the complement and some effective o-minimality results*](https://doi.org/10.1016/j.apal.2003.08.001), for the development of the complement argument.
- Related results include [Marek Karpinski and Angus Macintyre's generalization](https://doi.org/10.1007/s000290050055) and [Jean-Marie Lion's finiteness criterion](https://www.jstor.org/stable/3648591). Here the application gets the uniform bound directly from [Hilbert16's counting theorem](../DulacOmin/Counting.lean).

See also the [project credits](../CREDITS.md).
