module

public import DulacOmin.Interpretation
public import DulacOmin.FamiliesDefinable
public import Wilkie.CharbonnelLinearEquivClosure

@[expose] public section

/-!
# Charbonnel descriptions belong to the original geometric language

This direction is needed to use the definable cells in the complement
proof without silently enlarging the class of definable sets.
-/

noncomputable section
open Set Wilkie Hilbert16.Interior.Bridge

namespace DulacOmin

variable {T : Set Atom} {n : ℕ}

private theorem definable_literal {s : Set (RealEuclidean n)}
    (hs : s ∈ literalZeroSetFamily (functions T) n) : Definable T s := by
  obtain ⟨f,hf,rfl⟩ := hs
  exact .zeros hf.1 hf.2

theorem flat_projection {k : ℕ} (S : Set (RealEuclidean (n+k))) :
    realEuclideanExistentialProjection S = left n k '' S := by
  ext x
  constructor
  · rintro ⟨y,hy⟩
    exact ⟨realEuclideanAppend x y,hy,left_append x y⟩
  · rintro ⟨v,hv,rfl⟩
    refine ⟨right n k v, ?_⟩
    change realEuclideanAppend (realEuclideanTakeLeft v) (realEuclideanTakeRight v) ∈ S
    rwa [realEuclideanAppend_takeLeft_takeRight]

theorem definable_description (d : CharbonnelDescription (literalZeroSetFamily (functions T)) n) :
    Definable T d.carrier := by
  induction d with
  | base hn A hA => exact definable_literal hA
  | union d e ih ih' => exact ih.union ih'
  | integerAffineInter d L hL ih =>
      exact ih.inter (definable_literal (hL.mem_literalZeroSetFamily (geometric T)))
  | projection hn d ih =>
      rw [CharbonnelDescription.carrier_projection, flat_projection]
      exact ih.image _
  | topologicalClosure d ih => exact ih.closure

theorem definable_of_mem {s : Set (RealEuclidean n)} (h : s ∈ family T n) :
    Definable T s := by
  obtain ⟨d,rfl⟩ := h
  exact definable_description d

end DulacOmin
