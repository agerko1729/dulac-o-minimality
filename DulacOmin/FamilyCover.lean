module

public import DulacOmin.Pieces
public import DulacOmin.CellSlices
public import DulacOmin.Reflection
public import Wilkie.WilkieBoundedComplementAssembly

@[expose] public section

/-!
# A finite definable cover with connected fibres

Pad the parameter block by two dummy coordinates. This lets us use the
higher-arity cell cover also for unary sets and zero-dimensional parameters.
The fibre variables are changed by a linear isomorphism.
-/

noncomputable section
open Set Wilkie Hilbert16.Interior.Bridge

namespace DulacOmin

def padDim (P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P] := Module.finrank ℝ P + 2

def unpad (P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] :
    RealEuclidean (padDim P) →L[ℝ] P :=
  (coordinates P).toContinuousLinearMap.comp (left _ 2)

def pad (P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] :
    P →L[ℝ] RealEuclidean (padDim P) :=
  (realEuclideanAppendLinearEquiv _ 2).toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((coordinates P).symm.toContinuousLinearMap.prod 0)

variable {P X : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  {T : Set Atom} {S : Set (P × X)}

@[simp] theorem unpad_pad (p : P) : unpad P (pad P p) = p := by
  change coordinates P (left _ 2 (realEuclideanAppend ((coordinates P).symm p) 0)) = p
  rw [left_append, ContinuousLinearEquiv.apply_symm_apply]

theorem pieces_of_covers (hC : PositiveArityOMinimalWeakSetStructure (family T))
    (hcompl : Complemented T)
    (hcovers : WilkieBoundedProjectedClosedLiftCellCoverProperty (family T))
    (hs : Definable T S) : Nonempty (Pieces T S) := by
  let p := padDim P
  let q := Module.finrank ℝ X
  let e := coordinates X
  let enc := (realEuclideanAppendLinearEquiv p q).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (((pad P).comp (ContinuousLinearMap.fst ℝ P X)).prod
      (e.symm.toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ P X)))
  let dec := ((unpad P).comp (left p q)).prod (e.toContinuousLinearMap.comp (right p q))
  have he (z : P × X) : dec (enc z) = z := by
    change (unpad P (left p q (realEuclideanAppend (pad P z.1) (e.symm z.2))),
      e (right p q (realEuclideanAppend (pad P z.1) (e.symm z.2)))) = z
    rw [left_append, right_append, unpad_pad, e.apply_symm_apply]
  let A := dec ⁻¹' S
  have hn : 1 < p + q := by unfold p padDim; omega
  have hn' : 0 < p + q := by omega
  have hA : A ∈ family T (p+q) :=
    hs.interpret hC.toPositiveArityWeakSetStructure hcompl hn' dec
  obtain ⟨k,B,hB,hBmem,hproj⟩ := hC.ws6_closedLift hn' hA
  have hcover := hcovers hn hB hBmem
  rw [← hproj] at hcover
  obtain ⟨K⟩ := hcover
  let _ := K.indexFinite
  let I := {i : K.Index // (K.cell i).carrier ⊆ wilkieBoundedImage A}
  let piece := fun i : I => enc ⁻¹' wilkieBoundedPreimage (K.cell i).carrier
  refine ⟨⟨I, inferInstance, piece, ?_, ?_, ?_⟩⟩
  · intro i
    exact (definable_of_mem (wilkieBoundedPreimage_mem_charbonnelClosure
      hC.toPositiveArityWeakSetStructure hn' (K.cell i).carrier_mem)).pull enc
  · intro z
    constructor
    · intro hz
      have hm : enc z ∈ A := by change dec (enc z) ∈ S; rwa [he]
      have hb : wilkieBoundedMap _ (enc z) ∈ wilkieBoundedImage A := ⟨enc z,hm,rfl⟩
      obtain ⟨i,hzi⟩ := K.covers _ (wilkieBoundedMap_mem_openCube _ (enc z))
      have hi := (K.compatible i).resolve_right (fun hd => Set.disjoint_left.mp hd hzi hb)
      exact ⟨⟨i,hi⟩,hzi⟩
    · rintro ⟨i,hzi⟩
      obtain ⟨u,hu,heq⟩ := i.property hzi
      have hu' := wilkieBoundedMap_injective _ heq
      change dec u ∈ S at hu
      rwa [hu',he] at hu
  · intro i t
    have h := Cells.free_fibre (K.cell i).shape (K.contained i) (pad P t)
    exact (e.symm.toHomeomorph.isPreconnected_preimage).mpr h

end DulacOmin
