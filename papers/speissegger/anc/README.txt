Lean sources for O-minimality of correspondence maps and almost regular germs

Where to start

TwoConjectures.lean gives the Cartesian formulation of the two conjectures
in Speissegger's March 2022 lectures. One names full geometric maps and
short scalar germs. The other chooses short representatives of almost
regular germs. The parametric result concerns a local interpretation of
the 2018 proposal. See Appendix B for the scope of each claim.

Names below are relative to Speissegger. MethodsClaims.lean contains the
joint assertion. Methods.verified in MethodsProof.lean proves Methods.Claims.
Methods.Common adds polynomial section families to the simultaneous theorem
using the same language and germ radii. Methods.original identifies OldAt
with the body of Appendix.Common. Methods.to_appendix and Methods.to_paper
recover the preceding closed assertions. These comparisons and implications
use only the statement modules and Mathlib.

Guide to the additional statement modules

  PuiseuxQuestion             Convergent germs and the two reduction cases
  PuiseuxDescentQuestion      Arithmetic and strict decrease in both descents
  PuiseuxStandaloneQuestion   Separate existential endpoint theorem
  OrdersQuestion              First-order definability with real parameters
  AlgebraicQuestion           Pure-field formulas for polynomial sections
  StrataQuestion              Fixed analytic field, incidence and progression
  MethodsClaims               One interpretation for all simultaneous results

Puiseux.fixed_partition gives written endpoint entries. Puiseux.fixed uses
this reduction for the exact analytic rectangle equation. Puiseux.standalone
is checked separately from Methods.Claims. It shares endpoint rules and
the upper bound on isolated zeros with the other proofs. The earlier
sphere and parameter-family proofs still occur in Methods.common.

AlgebraicSections.Polynomial puts the pure-field requirement on the section
sets with the coefficients free. Tarski-Seidenberg identifies these sets
as semialgebraic outside Lean. Return graphs use the common expansion.
The entire sphere is used for both returns and isolation. Strata.Claims
chooses the stratification for one analytic tangent field at a time.

The earlier modules are unchanged

  PaperClaims         Cartesian and intrinsic fields, germs and passages
  AppendixClaims      Simultaneous extensions, isolation and counterexamples
  RayQuestion         Complex polynomials and complex power regions
  SaddleQuestion      Local analytic saddle families in a linear frame
  LeadingQuestion     Real logarithm, image and preimages
  LeafQuestion        Maximal leaves, ends and gates
  LeafChartQuestion   Failure of unrestricted scalar representatives
  PathQuestion        Strict distance bound and increasing homeomorphisms
  FixedQuestion       Exact equation on an open domain in the endpoint pairs
  BoundQuestion       Family bound on the number of distinct limit cycles
  SquareStatement     Failure of a product domain in a degree-seven family
  CubicQuestion       Two cubic examples of first hits in shrinking tubes

Extraction

In this anc directory, with Python 3.11 or later, run

    python extract.py speissegger
    cd speissegger/lean

extract.py checks the SHA-256 digest of lean-sources.json and restores 531
files in lean/ and 13 in checks/. It writes only to a new directory.
Keep the flat ancillary files beside the extracted folder.

Full build and verification

Use Lean 4.35.0, including Lake and the export and replay tools, and Git.
Keep the pinned revisions from lake-manifest.json. In the extracted lean
directory run

    lake build
    python ../../check_methods.py --all-checkers
    python ../../check_method_controls.py

For an offline build with a compiled checkout of the pinned Dulac project
and all its dependencies, replace DULAC by that checkout's absolute path.

    python build_local.py --dulac DULAC --audit Audit.lean
    python ../../check_methods.py --dulac DULAC --all-checkers
    python ../../check_method_controls.py --dulac DULAC

The upstream build is substantial. Allow several GB for replay in addition
to the libraries. The scripts use .lake/isolated/ and .lake/methods/ for
working files. No compiled libraries or proof exports are in the ZIP.

The main script can be run in four stages in the following order.

    python ../../check_methods.py --stage statement
    python ../../check_methods.py --stage proof
    python ../../check_methods.py --stage compare
    python ../../check_methods.py --stage kernels --all-checkers

For the offline route add --dulac DULAC to the two build commands. All
four stages are needed. Without --all-checkers the script replays the
proof in leanchecker and con-ron --verified only. The additional modes
are lean4lean, nanoda_bin, leanchecker-paranoid and con-leche.

Reference run

The build reused the 502 compiled original project modules and the pinned
libraries. It rebuilt 25 original statement modules without the research
libraries, then 23 ancillary modules in that environment. The proof build
compiled 157 ancillary modules. Warnings were treated as errors.

The entire statement export was byte-identical to the beginning of the
proof export. Lake compared 39 closed theorem types and checked the axioms
of 105 named targets. Only propext, Classical.choice and Quot.sound were
permitted. The five final cycle bound theorems excluded in inspect_export.py
were absent. The export begins with the statements, then eight Puiseux
theorems and their dependencies. check_methods.py tests that no name in
the following list occurs up to and including the last of these theorems.

  main
  Paper.verified
  Fixed.verified
  Fixed.of_given
  InitialValue.endpoint_graph
  InitialValue.families
  COne.monotone_passages
  COne.monotone_family
  Subanalytic.Phase.coverage
  Analytic.covered
  Analytic.compact_coverage
  Analytic.analytic_square_pull
  Singular.cover
  Singular.resolve_order
  Descent.resolve_order
  Descent.regular
  Prepare.Scale.compare
  Prepare.Bounded.factor
  Prepare.Factor.derivative
  Prepare.one_variable
  Prepare.two_variable
  Subanalytic.Approx.resolve_order

The exclusion list is relative to Speissegger. Other proof targets may
use these theorems. The separate statement export passed leanchecker.
The full export passed all six modes. Some modes share code. The replays
started on an export assembled from component builds. That export and
the full export from the clean ancillary build were compared byte for
byte and were identical. The reference digests are from a Windows build.

The first nanoda_bin run stopped on a memory allocation error with two
workers. The successful retry used one worker with the same proof bytes,
axiom restrictions and other settings. To use one worker, change
num_threads to 1 in the generated proof-nanoda.json and pass that file
to nanoda_bin. Ensure that the other five modes have also passed.

Statement export, 94,704,324 bytes, SHA-256
3e0d119c443e89ea9e93e9e00c82caea902a840eb20e55a6c1f40840760fbe50

Proof export, 1,471,131,090 bytes, SHA-256
54cfcf6be4312bb336a5854343d37f0011ff0500750ddc6c52b38350823d5d2e

The optional check_method_controls.py script accepted six originals and
rejected six modified definitions with identical names. The changes
removed the pure-field requirement, allowed non-strict descent, dropped
incidence on the sphere, excluded a pole, weakened the square example's
inlet quantifier and allowed earlier visits to the cubic target. The script
uses temporary copies. This tests statement identity, without deciding
the truth of the modified statements.

For the earlier, smaller checks use check_appendix.py and check_controls.py.
For the original project use replay.py or replay.py --two-conjectures,
adding --all-checkers for all six modes. See ../checks/*-replay.txt and
../checks/third-party.txt for the original records and upstream notices.

Principal revisions

Lean        eb6cafb7290e8bd5f2937522d8d804f58f02bafc
Mathlib     56a005855ea17e0b0958f73ec801ae140b0a1679
Dulac       add2524669959257b82388c5a0e7d5694039099f
Hilbert16   b415e7ba0ec3fc30b65fb2a4bc1564c7a0f9f2b2
JordanPick  7905cd4c75038b823a8204e5474996905dd50800

lean-toolchain selects the compiler. lake-manifest.json records the full
commit hashes for all 12 Git dependencies.
