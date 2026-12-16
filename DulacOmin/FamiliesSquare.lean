module

public import DulacOmin.FamiliesPartition
public import DulacOmin.FamiliesScale
public import DulacOmin.EdgeStrata

@[expose] public section

/-! # Monotone passage in the square from the written partitions -/

noncomputable section
open Set Dulac Hilbert16 Hilbert16.Interior Hilbert16.Interior.Bridge
namespace DulacOmin

def WrittenPartitions (T : Set Atom) : Prop :=
  ∀ d, ∃ P : FiniteSpace, ∃ H : Partition d P.X, ∀ i, WrittenEntry (defAtoms T) (H.chart i).entry

theorem squarePassage_of_partitions {T : Set Atom}
    (hw : WrittenPartitions T) (hf : Monotone.FamilyComponents T)
    (hdc : Monotone.DifferentiableChoice T) (hc : ComponentTheorem T) :
    SquarePassage T := by
  intro A _ _ _ d V K hp hv hk hsub
  obtain ⟨P, H, hH⟩ := hw (2 * d)
  let L := A × Fin H.count × RegularField (2 * d)
  have hG : Projection.Presented (fun l : L => H.set l.2) :=
    H.presented.reparam (fun l : L => l.2)
  obtain ⟨m, D, hD⟩ := Cuts.edgeCover hv hG (fun l : L => l.1) (fun l => hp l.1)
  obtain ⟨E, hE⟩ := Monotone.partition_covers hc hp hv H hH D (fun a q i => hD (a, i, q))
  let x := ContinuousLinearMap.fst ℝ ℝ ℝ
  have he : E.Covers x K := fun a u t ht hu =>
    hE a u t ht fun s hs => ⟨(hu s hs).1, hsub (hu s hs).2.1, (hu s hs).2.2⟩
  exact Monotone.runs_definable E x K hv hp.analytic hk hf hdc hc he

end DulacOmin
