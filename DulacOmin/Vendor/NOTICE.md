# Reused analytic preparation proofs

These Lean modules are adapted from Alex Gerko’s [Dulac finiteness project](https://github.com/agerko1729/dulac-finiteness/blob/ee7e4436647001309c77e6c2b99fa5a13893dc97/README.md), revision `ee7e4436647001309c77e6c2b99fa5a13893dc97`. Copyright © 2026 Alex Gerko. The project’s [0BSD software license](LICENSE) is reproduced here. Its [passage guide](https://github.com/agerko1729/dulac-finiteness/blob/ee7e4436647001309c77e6c2b99fa5a13893dc97/docs/Passages.md), [manuscript](https://github.com/agerko1729/dulac-finiteness/blob/ee7e4436647001309c77e6c2b99fa5a13893dc97/manuscript/paper.pdf) and [formalization record](https://github.com/agerko1729/dulac-finiteness/blob/ee7e4436647001309c77e6c2b99fa5a13893dc97/formalization.yaml) describe the mathematical sources, scope and changes to the written arguments.

We use `Dulac.Saddle.Diagonal.prepare` and `Dulac.SaddleNode.Semi.prepared` for local analytic changes of coordinates. The proofs and declarations retain their original names. We prefixed imports of the modules below with `DulacOmin.Vendor.` and added provenance notices. The remaining Dulac imports come from the pinned [Hilbert16 project](https://github.com/agerko1729/hilbert-16-uniform/tree/b415e7ba0ec3fc30b65fb2a4bc1564c7a0f9f2b2/Dulac). These changes avoid installing competing Lean libraries under the same name. The source project also credits Gerko’s earlier [FourCycles library](https://github.com/agerko1729/hilbert-16-quadratic) for analytic flow and trajectory code, [Mathlib](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679) and [Rado Kirov’s Jordan curve proof](https://github.com/rkirov/jordan_pick/tree/7905cd4c75038b823a8204e5474996905dd50800).

## File map

Each path relative to this directory links to the unmodified source at the pinned revision.
* [Dulac/Saddle/AnalyticPrimitives.lean](https://github.com/agerko1729/dulac-finiteness/blob/ee7e4436647001309c77e6c2b99fa5a13893dc97/Dulac/Saddle/AnalyticPrimitives.lean)
* [Dulac/Saddle/Axis.lean](https://github.com/agerko1729/dulac-finiteness/blob/ee7e4436647001309c77e6c2b99fa5a13893dc97/Dulac/Saddle/Axis.lean)
* [Dulac/Saddle/Briot.lean](https://github.com/agerko1729/dulac-finiteness/blob/ee7e4436647001309c77e6c2b99fa5a13893dc97/Dulac/Saddle/Briot.lean)
* [Dulac/Saddle/BriotArcs.lean](https://github.com/agerko1729/dulac-finiteness/blob/ee7e4436647001309c77e6c2b99fa5a13893dc97/Dulac/Saddle/BriotArcs.lean)
* [Dulac/Saddle/Change.lean](https://github.com/agerko1729/dulac-finiteness/blob/ee7e4436647001309c77e6c2b99fa5a13893dc97/Dulac/Saddle/Change.lean)
* [Dulac/Saddle/Normalization.lean](https://github.com/agerko1729/dulac-finiteness/blob/ee7e4436647001309c77e6c2b99fa5a13893dc97/Dulac/Saddle/Normalization.lean)
* [Dulac/Saddle/Separatrices.lean](https://github.com/agerko1729/dulac-finiteness/blob/ee7e4436647001309c77e6c2b99fa5a13893dc97/Dulac/Saddle/Separatrices.lean)
* [Dulac/Saddle/Straightening.lean](https://github.com/agerko1729/dulac-finiteness/blob/ee7e4436647001309c77e6c2b99fa5a13893dc97/Dulac/Saddle/Straightening.lean)
* [Dulac/SaddleNode/FiniteOrder.lean](https://github.com/agerko1729/dulac-finiteness/blob/ee7e4436647001309c77e6c2b99fa5a13893dc97/Dulac/SaddleNode/FiniteOrder.lean)
* [Dulac/SaddleNode/Jet.lean](https://github.com/agerko1729/dulac-finiteness/blob/ee7e4436647001309c77e6c2b99fa5a13893dc97/Dulac/SaddleNode/Jet.lean)
* [Dulac/SaddleNode/Order.lean](https://github.com/agerko1729/dulac-finiteness/blob/ee7e4436647001309c77e6c2b99fa5a13893dc97/Dulac/SaddleNode/Order.lean)
* [Dulac/SaddleNode/Preparation.lean](https://github.com/agerko1729/dulac-finiteness/blob/ee7e4436647001309c77e6c2b99fa5a13893dc97/Dulac/SaddleNode/Preparation.lean)
* [Dulac/SaddleNode/Raise.lean](https://github.com/agerko1729/dulac-finiteness/blob/ee7e4436647001309c77e6c2b99fa5a13893dc97/Dulac/SaddleNode/Raise.lean)
* [Dulac/SaddleNode/Strong.lean](https://github.com/agerko1729/dulac-finiteness/blob/ee7e4436647001309c77e6c2b99fa5a13893dc97/Dulac/SaddleNode/Strong.lean)
* [Dulac/Surface/Difference.lean](https://github.com/agerko1729/dulac-finiteness/blob/ee7e4436647001309c77e6c2b99fa5a13893dc97/Dulac/Surface/Difference.lean)
