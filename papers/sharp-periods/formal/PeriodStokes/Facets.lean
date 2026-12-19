module

public import PeriodStokes.Slice

@[expose] public section

/-!
# Two kinds of affine simplex faces
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Stokes

open SharpLN.LN Set MeasureTheory Cycles Volumes Filter
open scoped Topology

variable {n : ℕ}

def total (n : ℕ) : RealSpace n →L[ℝ] ℝ := ∑ i, ContinuousLinearMap.proj i

theorem total_apply (x : RealSpace n) : total n x = ∑ i, x i := by simp [total]

theorem total_frame (i : Fin n) : total n (frame n i) = 1 := by simp [total_apply,frame_apply]

def lowerMap (i : Fin (n+1)) : RealSpace n →L[ℝ] RealSpace (n+1) :=
  ContinuousLinearMap.pi (i.insertNth (0 : RealSpace n →L[ℝ] ℝ) (fun j => ContinuousLinearMap.proj j))

def upperMap (i : Fin (n+1)) := lowerMap i - (total n).smulRight (frame (n+1) i)

theorem lowerMap_apply (i : Fin (n+1)) (x : RealSpace n) : lowerMap i x = bottom i x := by
  ext j
  refine i.succAboveCases ?_ (fun k => ?_) j <;> simp [lowerMap,bottom,ins]

theorem upperMap_apply (i : Fin (n+1)) (x : RealSpace n) :
    top i x = upperMap i x + frame (n+1) i := by
  unfold top
  rw [ins_eq]
  change slack x • _ + _ = lowerMap i x - total n x • _ + _
  rw [slack,sub_smul,one_smul,lowerMap_apply,total_apply]
  abel

theorem lowerMap_frame (i : Fin (n+1)) (j : Fin n) : lowerMap i (frame n j) = frame (n+1) (i.succAbove j) := by
  rw [lowerMap_apply]
  ext k
  refine i.succAboveCases ?_ (fun l => ?_) k <;> simp [bottom,ins,frame_apply]

theorem upperMap_frame (i : Fin (n+1)) (j : Fin n) :
    upperMap i (frame n j) = frame (n+1) (i.succAbove j) - frame (n+1) i := by
  change lowerMap i _ - total n (frame n j) • _ = _
  rw [lowerMap_frame,total_frame,one_smul]

theorem bottom_derivative (i : Fin (n+1)) (x : RealSpace n) : HasFDerivAt (bottom i) (lowerMap i) x := by
  rw [← funext (lowerMap_apply i)]
  exact (lowerMap i).hasFDerivAt

theorem top_derivative (i : Fin (n+1)) (x : RealSpace n) : HasFDerivAt (top i) (upperMap i) x := by
  rw [funext (upperMap_apply i)]
  exact (upperMap i).hasFDerivAt.add_const _

theorem total_top (i : Fin (n+1)) (x : RealSpace n) : total (n+1) (top i x) = 1 := by
  rw [total_apply,Fin.sum_univ_succAbove _ i]
  simp [top,ins,slack]

theorem remove_top (i : Fin (n+1)) (x : RealSpace n) : i.removeNth (top i x) = x := by
  simp [top,ins]

theorem top_remove (i : Fin (n+1)) (x : RealSpace (n+1)) (hx : total (n+1) x = 1) :
    top i (i.removeNth x) = x := by
  rw [total_apply,Fin.sum_univ_succAbove _ i] at hx
  have hi : slack (i.removeNth x) = x i := by
    change 1 - ∑ j, x (i.succAbove j) = x i
    linarith
  simp [top,ins,hi]

theorem remove_mem (i : Fin (n+1)) {x : RealSpace (n+1)} (hx : x ∈ simplex (n+1)) :
    i.removeNth x ∈ simplex n := by
  have he : ins i (i.removeNth x) (x i) = x := by simp [ins]
  rw [← he] at hx
  exact ((ins_mem _ _ _).mp hx).1

end SharpPeriods.Stokes
