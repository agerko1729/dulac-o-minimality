module

public import PeriodIntrinsic.Costs
public import PeriodIntrinsic.Faces
public import PeriodIntrinsic.ScalarDef

@[expose] public section

/-!
# Finite comparison for chartwise periods on the selected slots
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Intrinsic

open scoped BigOperators

open SharpLN.LN SharpPeriods.Boxes SharpPeriods.Cycles Set Triangulating Transport Transport.Flags Chains Counts

open Volumes hiding Fits
open Cycles.Size (Fits height)

namespace Sections

variable {a N j d : ℕ} {X : Type} [TopologicalSpace X] {W : Set (RealSpace a)}
  (A : Sections a X) (T : Triangulation A.bundle W) (R : T.Realization A.ambient d)

def values := T.values (R.data A.upper) (R.data A.correction)

def compare (ha : A.Semi) (he : R.coordinates = A.frame.map) :
    Comparison A.pairing (W ∩ A.used) (A.values T R) := by
  apply Forms.compare (L := A.pairing) T (R.data A.upper) (R.data A.correction)
    (fun _ _ _ => rfl) inter_subset_left
  intro t ht
  apply R.evaluates_of_fiber t ht.1
  unfold Triangulation.Realization.ambient
  rw [he]
  exact A.evaluates ha ht.2

theorem scalars (hA : A.Bounded N j) (he : R.coordinates = A.frame.map)
    (hv : Fits N j T.vertices) (hd : Fits N j d) :
    Scalars (W ∩ A.used) (A.values T R) (Counts.upper (j+44) N) := by
  have ha : Fits N j a := (Nat.le_add_right _ _).trans hA.size
  have hm : Fits N j A.ambient := (Nat.le_add_left _ _).trans hA.size
  refine ⟨(count_bound T hA.degree hv).widen (by omega),fun i s => ?_⟩
  unfold values Triangulation.values
  generalize (T.numbering A.dimension).symm i = w
  rcases w with σ | σ
  · exact face_scalar (Y := univ) R he hA.top inter_subset_left
      (fun _ ht => (A.equations _ ht.2).top) (fun t ht x _ => (underlying (T.inFiber t ht) x).2)
      ha hA.degree hm hd σ (fun _ => mem_univ _) (coord s)
  · have hn := σ.property.2.2
    have hlo : Fits N j A.dimension.pred := (Nat.pred_le _).trans hA.degree
    exact face_scalar R he (hA.lower hn) inter_subset_left
      (fun _ ht => (A.equations _ ht.2).lower hn)
      (fun t ht x hx => ⟨(underlying (T.inFiber t ht) x).2,maps_relative (T.inFiber t ht) hx⟩)
      ha hlo hm hd (lowerInclusion _ _ _ σ) σ.property.2.1 (coord s)

end Sections

end SharpPeriods.Intrinsic
