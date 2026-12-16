module

public import DulacOmin.FamiliesSquare
public import DulacOmin.EndpointsSupply
public import Hilbert16.Interior.SceneFinal

@[expose] public section

/-!
# Supplying the polynomial partitions

This uses the same reduction as
[`Hilbert16.Interior.Bridge.written_atlas`](https://github.com/agerko1729/hilbert-16-uniform/blob/b415e7ba0ec3fc30b65fb2a4bc1564c7a0f9f2b2/Hilbert16/Interior/BridgeFinal.lean)
and retains the noninterior points of the partition for the edge tests.
-/

noncomputable section
open Hilbert16.Interior Hilbert16.Interior.Bridge
namespace DulacOmin

theorem writtenPartitions_of_supply {T : Set Atom} (h : Supply T) : WrittenPartitions T :=
  fun d => Scene.written_partition (d := d) (fun U => Scene.complete U (defAtoms T) (supply_definable h))

theorem squarePassage_of_supply {T : Set Atom} (h : Supply T) (hf : Monotone.FamilyComponents T)
    (hdc : Monotone.DifferentiableChoice T) (hc : ComponentTheorem T) : SquarePassage T :=
  squarePassage_of_partitions (writtenPartitions_of_supply h) hf hdc hc

end DulacOmin
