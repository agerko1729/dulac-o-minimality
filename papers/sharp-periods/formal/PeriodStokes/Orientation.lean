module

public import PeriodStokes.Facets
public import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin

@[expose] public section

/-!
# Orientation of the sloping face
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Stokes

open SharpLN.LN Set MeasureTheory Cycles Volumes Filter
open scoped Topology

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type*} [AddCommGroup X] [Module ℝ X]

/-- Subtract the initial vector from all the others. -/
theorem shear (η : X [⋀^Fin (n+1)]→ₗ[ℝ] E) (v : Fin (n+1) → X) :
    η (Fin.cons (v 0) (fun i : Fin n => v i.succ-v 0)) = η v := by
  classical
  let w (s : Finset (Fin (n+1))) (i : Fin (n+1)) := if i ∈ s then v i-v 0 else v i
  have aux (s : Finset (Fin (n+1))) (hs : 0 ∉ s) : η (w s) = η v := by
    induction s using Finset.induction_on with
    | empty => simp [w]
    | insert i s hi ih =>
      have h₀ : i ≠ 0 := by rintro rfl; simp at hs
      have h₁ : 0 ∉ s := fun h => hs (Finset.mem_insert_of_mem h)
      have he : w (insert i s) = Function.update (w s) i (w s i-w s 0) := by
        ext j
        by_cases hj : j = i <;> simp [w,hj,hi,h₁]
      have hz : η (Function.update (w s) i (w s 0)) = 0 :=
        η.map_eq_zero_of_eq _ (by simp [h₀.symm]) h₀
      rw [he,η.map_update_sub,Function.update_eq_self,hz,sub_zero,ih h₁]
  have he : Fin.cons (v 0) (fun i : Fin n => v i.succ-v 0) = w (Finset.univ.erase 0) := by
    ext j
    refine Fin.cases ?_ (fun i => ?_) j <;> simp [w]
  rw [he,aux _ (by simp)]

theorem bottom_columns (i : Fin (n+1)) : columns (lowerMap i) = i.removeNth (frame (n+1)) :=
  funext (lowerMap_frame i)

theorem top_columns : columns (upperMap (0 : Fin (n+1))) =
    fun i : Fin n => frame (n+1) i.succ - frame (n+1) 0 := by
  ext i : 1
  simp [columns,upperMap_frame]

/-- Wedge the form with the sum of the coordinate differentials.
Only its first term survives on the sheared frame. -/
theorem orientation (ω : Form n (n+1) E) :
    ω (columns (upperMap 0)) =
      ∑ i : Fin (n+1), (-1 : ℤ)^i.val • ω (i.removeNth (frame (n+1))) := by
  let v := frame (n+1)
  let w : Fin (n+1) → RealSpace (n+1) := Fin.cons (v 0) (columns (upperMap 0))
  let f := (total (n+1)).toLinearMap.smulRight ω.toAlternatingMap
  let η := AlternatingMap.alternatizeUncurryFin f
  have he : η w = η v := by simpa only [w,top_columns] using shear η v
  have hf (x : RealSpace (n+1)) (θ : Fin n → RealSpace (n+1)) :
      f x θ = total (n+1) x • ω θ := rfl
  simp only [η,AlternatingMap.alternatizeUncurryFin_apply,hf] at he
  have hv (i : Fin (n+1)) : total (n+1) (v i) = 1 := total_frame _
  have hw (i : Fin n) : total (n+1) (w i.succ) = 0 := by
    simp only [w,Fin.cons_succ,top_columns,map_sub,total_frame,sub_self]
  rw [Fin.sum_univ_succ] at he
  simp only [hw,zero_smul,smul_zero,Finset.sum_const_zero,add_zero,hv,one_smul] at he
  simpa [w,v,total_frame] using he

end SharpPeriods.Stokes
