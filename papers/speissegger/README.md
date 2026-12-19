# O-minimality of correspondence maps and almost regular germs

[Paper (42 pages)](speissegger-arxiv.pdf) · [LaTeX](main.tex) · [arXiv source ZIP](speissegger-arxiv.zip) · [Submission metadata](metadata.txt)

[Referee review](REVIEW.md) · [Review PDF](speissegger-referee-review.pdf) · [Verification record](verification.txt) · [Lean build instructions](anc/README.txt)

This is an AI-assisted research manuscript with a blank byline. The review records objections, corrections and limits of the formal checks. It is not independent human peer review.

## Results

- **Theorem A** addresses the [sphere correspondence conjecture](https://math.mcmaster.ca/~speisseg/blog/?p=14380) and the [almost regular germ conjecture](https://math.mcmaster.ca/~speisseg/blog/?p=14452) in Speissegger’s March 2022 lectures. One o-minimal expansion defines the full geometric graphs, their scalar endpoint germs and short representatives of all almost regular germs. Arbitrary full scalar intervals can fail.
- **Theorem B** gives joint definability, including the initial data, for maximal solutions of globally subanalytic families of scalar equations with continuously differentiable right sides on open phase fibres.
- **Theorem C** treats a local interpretation of the [2018 proposal](https://arxiv.org/abs/1804.03585). The graphs are partial, with prescribed oriented passages. For each polynomial degree, semialgebraic families of sections detect limit cycles by isolated fixed points. The return graphs use the larger expansion. First hits after arbitrarily many extra circuits can fail to be definable jointly.

[The earlier Dulac paper](https://github.com/agerko1729/o-minimality/blob/add2524669959257b82388c5a0e7d5694039099f/paper/paper.pdf) already treated joint polynomial first returns. Section 1.1 identifies the inputs from that work and the [Hilbert16 exposition](https://hexagonmath.org/2612.02523v1). This work supplies no numerical bound by degree.

## Lean entry points

| Result | Statement | Proof |
| --- | --- | --- |
| Simultaneous theorem | [MethodsClaims](anc/MethodsClaims.lean) | [MethodsProof](anc/MethodsProof.lean) |
| Puiseux reduction | [Cases](anc/PuiseuxQuestion.lean) and [descent](anc/PuiseuxDescentQuestion.lean) | [Reduction](anc/PuiseuxReduction.lean) and [fixed rectangle](anc/PuiseuxFixed.lean) |
| Separate rectangle theorem | [PuiseuxStandaloneQuestion](anc/PuiseuxStandaloneQuestion.lean) | [PuiseuxStandalone](anc/PuiseuxStandalone.lean) |
| Polynomial sections | [AlgebraicQuestion](anc/AlgebraicQuestion.lean) | [AlgebraicProof](anc/AlgebraicProof.lean) |
| Stratification of one analytic field | [StrataQuestion](anc/StrataQuestion.lean) | [StrataProof](anc/StrataProof.lean) |
| Uniform choice and progression | [UniformQuestion](formal/UniformQuestion.lean) · [JointQuestion](formal/JointQuestion.lean) | [UniformProof](formal/UniformProof.lean) · [JointProgression](formal/JointProgression.lean) |
| Unique outgoing cell | [OutgoingQuestion](formal/OutgoingQuestion.lean) | [Analytic](formal/Outgoing.lean) · [Smooth family](formal/OutgoingSmooth.lean) |
| Joint local equations for scalar equations | [WindowsQuestion](formal/WindowsQuestion.lean) | [WindowsProof](formal/WindowsProof.lean) |
| Semialgebraic sections in the simultaneous expansion | [ExtensionsQuestion](formal/ExtensionsQuestion.lean) | [Extensions](formal/Extensions.lean) |

The [short Cartesian statement](anc/TwoConjectures.lean) can be read without the proofs. [AppendixClaims](anc/AppendixClaims.lean) includes the polycycle examples. Appendix B records the scope of the submission. The [later proofs and checks](../../docs/Extensions.md) include Tarski–Seidenberg and the uniform choice argument.

This is a separate Lean project pinned to version 4.35.0 and earlier dependency revisions. Building the repository root alone does not check this paper. The [source archive](anc/lean-sources.json) restores 544 project files and records. [The replay script](anc/check_methods.py) compares 39 closed types and checks 105 targets. [Six negative controls](anc/check_method_controls.py) test statement identity. The submission ZIP contains one TeX manuscript and the ancillary sources. The review and the record of the build are separate.
