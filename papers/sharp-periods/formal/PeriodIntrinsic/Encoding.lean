module

public import PeriodIntrinsic.Pieces
public import PeriodForms.Tree

@[expose] public section

/-!
# Charts given by polynomial graph descriptions
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Intrinsic

open scoped BigOperators

open SharpLN.LN SharpPeriods.Boxes SharpPeriods.Cycles Set Triangulating Counts

open Volumes hiding Fits
open Cycles.Size (Fits height)

variable {a n m N j : ℕ}

namespace Atlas

structure Trees (A : Atlas a n m) (N : ℕ) : Prop where
  count : A.count ≤ N
  width : ∀ i, (A.chart i).width ≤ N
  graph : ∀ i, TemplateBound (mapGraph (A.chart i).source (A.chart i).map) N

theorem Trees.bounded {A : Atlas a n m} (h : A.Trees N) : A.Bounded N 2 :=
  ⟨(Size.Fits.start h.count).widen (by decide),fun i => (Size.Fits.start (h.width i)).widen (by decide),
    fun i => Forms.signs_tree (h.graph i)⟩

end Atlas

/-- A coefficient can depend on the ambient variables as well as the
chart coordinates. The list of fixed alternating forms is unrestricted. -/
structure ListChart (a n m : ℕ) where
  coordinates : ℕ
  terms : ℕ
  source : Set (RealSpace (a+m))
  coord : RealSpace (a+m) → RealSpace coordinates
  coeff : RealSpace ((a+m)+coordinates) → RealSpace terms
  tensors : Fin terms → Form n coordinates ℂ

namespace ListChart

variable (A : ListChart a n m)

def full (x : RealSpace (a+m)) := Fin.append (A.coord x) (A.coeff (Fin.append x (A.coord x)))

def projection := Cycles.rows (Fin.castAdd A.terms : Fin A.coordinates → _)

def chart : Chart a n m where
  width := A.coordinates+A.terms
  source := A.source
  map := A.full
  constant := 0
  tensors := Fin.append (fun _ => 0) (fun i => (A.tensors i).compContinuousLinearMap A.projection)

theorem field_eq (z : RealSpace (A.coordinates+A.terms)) (v : Fin n → RealSpace (A.coordinates+A.terms)) :
    A.chart.field z v = ∑ i, (suffix z i) • A.tensors i (A.projection ∘ v) := by
  have hs (i : Fin A.terms) : z (Fin.natAdd A.coordinates i) = suffix z i := by
    conv_lhs => rw [← append_split z]
    exact Fin.append_right ..
  let q : Fin (A.coordinates+A.terms) → Form n (A.coordinates+A.terms) ℂ :=
    Fin.append (fun _ => 0) (fun i => (A.tensors i).compContinuousLinearMap A.projection)
  change (0 + ∑ i, z i • q i) v = _
  rw [zero_add,Fin.sum_univ_add]
  simp only [q,Fin.append_left,Fin.append_right,smul_zero,Finset.sum_const_zero,zero_add,
    ContinuousAlternatingMap.sum_apply,ContinuousAlternatingMap.smul_apply,hs]
  rfl

end ListChart

end SharpPeriods.Intrinsic
