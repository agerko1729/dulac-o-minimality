# Checking the formal results

## Build from source

Use [Lean 4.35.0](../lean-toolchain) and the [pinned dependencies](../lake-manifest.json).
Start in the repository root.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

The default build also includes `SharpLN` and `SharpPeriods`. Run
`lake env lean SharpLNAudit.lean` for the [LN-exponential proof](SharpLN.md).
The audit above and the release record below concern `DulacOmin` and `Wilkie`. See the
[supplementary checks](Extensions.md) for the period audit and the other
proofs, including the new analytic proof of Theorem 8.2.

The cache command supplies Mathlib build products. Allow time and disk
space to build the Hilbert16 dependency. Its [own verification
record](https://github.com/agerko1729/hilbert-16-uniform/blob/b415e7ba0ec3fc30b65fb2a4bc1564c7a0f9f2b2/docs/Verification.md)
describes that project.

## What the audit tests

[Audit.lean](../Audit.lean) restates four properties. It checks the
quantifier order and finite unary decomposition in the smaller
language, actual first hits in a sector, the positive-time regular
solution relation for polynomial parameters and the convention for
the open part of a return segment. The [proof guide](Proofs.md) links
to the definitions and describes the hypotheses.

The script also loads private proof bodies. It requires the central
propositions to be theorems with no free hypotheses or universe
parameters. It checks that every file under `DulacOmin/` and
`Wilkie/` belongs to the import graph and that each
[export target](targets.txt) is a theorem. It follows the dependencies
of all project declarations, including private ones. The only axioms
it accepts are `propext`, `Classical.choice` and `Quot.sound`.
It rejects `sorryAx` and any dependence on the final Hilbert16
theorems `theoremA`, `H_finite` and `ODE.uniform`.

## Replay the proofs

In a POSIX shell run the following from the repository root. The full
export includes theorems and the declarations they use. Keep exporter
diagnostics separate from the proof file.

```sh
lake env leanexport DulacOmin -- $(cat docs/targets.txt) > .lake/solution.ndjson
leanchecker --from-export .lake/solution.ndjson
lean4lean --import .lake/solution.ndjson
con-ron --verified --jobs=2 .lake/solution.ndjson
```

In PowerShell, this Python command writes the same stream without
text encoding conversion. Run the three checker commands above after
the export.

```powershell
python -c "import subprocess as s, pathlib as p; ts=p.Path('docs/targets.txt').read_text().split(); f=open('.lake/solution.ndjson','wb'); s.run(['lake','env','leanexport','DulacOmin','--',*ts],stdout=f,check=True); f.close()"
```

## Release checks on Windows

The release build used Lean 4.35.0, commit
`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`. We checked the eleven
dependency revisions against the Lake manifest. We used cached
Mathlib build products and invoked `lean -o` in import order to
compile the 3,145 needed upstream modules from Hilbert16, its bundled
Dulac sources and JordanPick. We rebuilt the 384 project library
modules into a fresh output directory and checked that the build
products used under `lake env` matched them byte for byte.

`lake env lean Audit.lean` passed. The traversal covered **10,519
project declarations**, of which **7,243 are theorems**, and visited
**118,198 declarations** including transitive dependencies. These counts
include the adapted libraries. The four explicit axiom reports for
`common_expansion`, `named_maps`, `physical_maps` and `dulac_transition`
each list exactly the three permitted axioms. All 38 export targets
were present. None of the three excluded Hilbert16 conclusions occurred
in the dependency traversal.

We scanned the exported stream for all 38 target proofs and the three
axiom declarations. The file was 1,365,449,646 bytes, with SHA-256
`266c8d916415d5249eae6315fb783dcb7332aa5d1aefa89dd1a28a5529e6ef21`.
The export is reproducible from the sources and is omitted from the
repository. Exports from other environments may have different hashes.

| Checker | Report on this export |
| --- | --- |
| `leanchecker --from-export` | Lean's default kernel accepted the solution. |
| `lean4lean --import` | Checked 110,694 declarations. |
| `con-ron --verified --jobs=2` | Accepted 110,697 declarations. |

All three exited successfully. Their counts are for the selected
proofs and their dependencies. The audit above starts from every
project declaration.

## Scope

A kernel replay checks the exported proofs against their types.
Correspondence with a mathematical statement depends on the
definitions in those types. In particular, the original analytic extension in
this release takes a proper resolution as input, even though its proof
uses only standard axioms. This premise appears in the theorem
statement. It is absent from the two main theorems and the polynomial
topological-saddle theorem.

For the manuscript checks and the hashes identifying the LaTeX and
PDF, see the [three-round review](Review.md).
