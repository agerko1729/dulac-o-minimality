# Supplementary Lean proofs

The original release records describe the proofs available at submission.
The results below use the same definitions and leave the archived sources
and their verification records intact.

## Where to start

| Paper | Result | Statement |
| --- | --- | --- |
| Dulac, Theorem 8.2 | Definability of prescribed transitions and actual sector first hits without the resolution hypothesis | [AnalyticChartClaims](../papers/speissegger/formal/SaddleCheck.lean) |
| Correspondence maps, Appendix B | Uniform strata, outgoing cells, joint progression, local endpoint equations and semialgebraic polynomial sections | [Extensions.Claims](../papers/speissegger/formal/ExtensionsQuestion.lean) |
| Kneser, §9 | Identification of the translated logarithmic cells, normalized Abel coordinate and inverse with the released function | [Identification](../papers/kneser/formal/KneserHistoryQuestion.lean) · [Proof guide](../papers/kneser/formal/README.md) |
| LN and Pfaffian structures, Theorem 1.1 | Sharp cell decomposition and component bounds for analytic Pfaffian extensions with simultaneous original charges | [OriginalClaims](../SharpPfaffian/Pfaffian/Original.lean) · [Proof guide and verification](SharpPfaffian.md) |
| LN and Pfaffian structures, §11.6 | Scalar intersection bound from the full rule graph and failure of a uniform bound from a fixed local restriction | [Charged intersections](../papers/sharp-ln/formal/ChargedCrossings.lean) · [ChargeObstruction](../papers/sharp-ln/formal/PfaffianCharge.lean) |
| Algebraic periods, §§2, 4 and 5 | Special period families, quantified domains, sharp cell decomposition, integral reductions and flat equations for weighted volumes | [Entry](../papers/sharp-periods/formal/PeriodResults.lean) · [Proof guide](../papers/sharp-periods/formal/README.md) · [Verification](SharpPeriods.md) |

**Theorem 1.1 of the period paper remains open in Lean.** The missing
part is the reduction of general period data to analytic expressions
with the specified complexity. The Pfaffian and period proofs both
use the [LN-exponential theorem](SharpLN.md) in the root Lake project.

## Rebuild and replay

Run from the repository root with Git, Python 3.11 or later, the
[Lean toolchain](../lean-toolchain) and the [pinned dependencies](../lake-manifest.json).
The first build may take substantial time and disk space.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
lake env lean SharpLNAudit.lean
python scripts/check_extensions.py all --replay
```

To check just one group, replace `all` with `periods`, `kneser`,
`speissegger`, `sharp-ln`, `sharp-periods` or `pfaffian`.

The [build script](../scripts/check_extensions.py) generates group-specific
Lake configurations in `.lake/`. It extracts the Speissegger sources
from the checked archive and compares the extracted Lean files byte for
byte on reuse. SharpLN is available in the checkout. Its original sources
were merged from `fda4407` and use the root toolchain and dependency manifest.

Each command builds the entry module and runs the
[dependency audit](../scripts/AuditAdditions.lean). The audit requires
every supplementary module for the group to be imported and every named
target to be a theorem. A second name on a target line specifies the
exact closed proposition required of the theorem. The audit follows the
types and bodies of all supplementary declarations, including private
ones. It permits only `propext`, `Classical.choice` and `Quot.sound`
as axioms. It also excludes the three final Hilbert16 cycle theorems
and the two final Dulac cycle bounds.

With `--replay` the script exports the listed theorems and their
dependencies to `.lake/<group>.ndjson`. It checks that the stream
contains all requested proof bodies and only allowed axioms, then
invokes `leanchecker --from-export`. A failing build, audit or replay
stops the command. Omit `--replay` to skip the export and kernel replay.

## Initial verification at `dd852f7`

The [Pfaffian audit](SharpPfaffian.md#verification) and the
[period audit](SharpPeriods.md#verification) record the subsequent checks.
The `sharp-periods` entry in the original checksum list below applies to
the smaller export at `dd852f7`. Use the
[current period checksum](periods-export.sha256) for the expanded target list.

The check on Windows used Lean 4.35.0 and the root dependencies at
`8627cd3`. The root `SharpPeriods` and Kneser commands above ran through
Lake. The larger projects used direct `lean -o` builds in import order
and the same audit, exporter and kernel replay commands. All new proof
modules compiled with `autoImplicit=false` and `warningAsError=true`.
The original sources generated some warnings
and Lake reported older import syntax in the Kneser project.

| Group and target list | New proof modules | Theorem targets | Declarations in new modules | Visited including dependencies |
| --- | ---: | ---: | ---: | ---: |
| [periods](period-targets.txt) | 7 | 12 | 287 | 51,468 |
| [kneser](../papers/kneser/formal/targets.txt) | 15 | 1 | 183 | 50,657 |
| [speissegger](../papers/speissegger/formal/targets.txt) | 36 | 19 | 399 | 119,444 |
| [sharp-ln](../papers/sharp-ln/formal/targets.txt) | 14 | 13 | 231 | 68,137 |
| [sharp-periods](../papers/sharp-periods/formal/targets.txt) | 15 | 30 | 558 | 68,763 |

The 75 targets include the pinned SharpLN theorem. Counts of visited
declarations overlap across groups. Four negative controls checked that
the audit rejects an unused private axiom, an incorrect expected type,
a missing target and an inductive type listed as a theorem.
Two further controls rejected an export missing the requested proof
body and an export containing an unapproved axiom.

The [SHA-256 list](extension-exports.sha256) identifies the five
proof streams checked here. Other environments may produce different
bytes. To compare exports in a POSIX shell, run
`sha256sum -c docs/extension-exports.sha256` from the root.

The [original root audit](Verification.md) passed with its recorded
counts. Re-exporting its 38 targets reproduced the release SHA-256
exactly and the default kernel accepted the export.

### Additional checkers

**Lean's default kernel, `lean4lean` and Nanoda accepted all five
exports.** Each checked the same bytes for a given group.
`con-ron --verified` also accepted `periods`, `kneser` and
`speissegger`. The two runs on exports using SharpLN were stopped
without a verdict after about 25 minutes. A progress trace for
`sharp-periods` narrowed the delay to `graph_piece`, `band_piece` and
`lift` in the pinned `SharpLN.Presentation.CompactInduction.Estimates`
namespace.

For a second replay, run `lean4lean --import .lake/<group>.ndjson`.
For a third, save the configuration below as `.lake/nanoda.json`,
change the export path to the desired group, and run
`nanoda_bin .lake/nanoda.json` from the root.

```json
{
  "use_stdin": false,
  "export_file_path": ".lake/speissegger.ndjson",
  "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
  "unpermitted_axiom_hard_error": true,
  "num_threads": 6,
  "nat_extension": true,
  "string_extension": true
}
```

## How the dynamics proofs fit together

The [saddle argument](../papers/speissegger/formal/AnalyticSaddle.lean)
uses a small ball in the orbital chart. The chart bounds crossings and
the later sphere and plane results name the monotone passages in the
original expansion. This proves the topological saddle result at any
centre. It leaves the separate geometric resolution theorem untouched.

The [planar construction](../papers/speissegger/formal/FamilyPlanar.lean)
ranks finite boundary fibres, splits at changes of sign or tangency,
and refines vertical lines using closures in each parameter fibre.
Empty entries let one finite index set work for the whole family.
Membership and the transversality flags are jointly globally subanalytic.
Each specialized cell is also definable over the individual velocity graph.

On the sphere, the input graph need only be globally subanalytic **on
the sphere**. For tangent fields that are $C^1$ in phase, every regular
point, including the chart pole, has a unique outgoing cell.
[Forward and backward progression](../papers/speissegger/formal/JointQuestion.lean)
are jointly definable functions, with the default value recomputed for
each direction. Analytic fields retain the agreement with the maximal
leaf definition.

For the scalar equations in Theorem B, the
[endpoint result](../papers/speissegger/formal/WindowsQuestion.lean)
gives one jointly definable equation on a fibrewise open domain.
It is analytic in the endpoints and its last partial derivative is one.
The analytic phase region misses only a set with empty interior in each
fibre. This deduction uses the joint solution theorem. It leaves the
free intermediate labels of the archived proof unchanged.

The [section proof](../papers/speissegger/formal/SemialgebraicSections.lean)
uses [real Tarski–Seidenberg](../papers/speissegger/formal/SemialgebraicProjection.lean).
Semialgebraicity is generated by polynomial sign tests and Boolean
operations. Projection closure is proved. The equivalence with
ordered-field definability applies with coefficient variables free.
The [joint theorem](../papers/speissegger/formal/Extensions.lean)
uses the same germ radii and language for the earlier conclusions and
the new ones. Equality of the manuscript's and Lean's expansions
remains an open question.
