module

public import PeriodCycles.Simplex
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

@[expose] public section

/-!
# Coordinate lines in the simplex
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Stokes

open SharpLN.LN Set MeasureTheory Cycles Volumes Filter
open scoped Topology

variable {n : ℕ}

def ins (i : Fin (n+1)) (y : RealSpace n) (t : ℝ) : RealSpace (n+1) := i.insertNth t y

def slack (y : RealSpace n) := 1-∑ j, y j

def top (i : Fin (n+1)) (y : RealSpace n) := ins i y (slack y)

def bottom (i : Fin (n+1)) (y : RealSpace n) := ins i y 0

theorem slack_nonneg {y : RealSpace n} (hy : y ∈ simplex n) : 0 ≤ slack y := sub_nonneg.mpr hy.2

theorem ins_mem (i : Fin (n+1)) (y : RealSpace n) (t : ℝ) :
    ins i y t ∈ simplex (n+1) ↔ y ∈ simplex n ∧ t ∈ Icc 0 (slack y) := by
  have he : (∑ j, ins i y t j) = t + ∑ j, y j := by
    rw [Fin.sum_univ_succAbove _ i]
    simp [ins]
  change ((∀ j, 0 ≤ ins i y t j) ∧ _) ↔ ((∀ j, 0 ≤ y j) ∧ _) ∧ 0 ≤ t ∧ t ≤ 1-∑ j, y j
  rw [he]
  constructor
  · rintro ⟨h,hu⟩
    have ht : 0 ≤ t := by simpa [ins] using h i
    exact ⟨⟨fun j => by simpa [ins] using h (i.succAbove j),by linarith⟩,ht,by linarith⟩
  · rintro ⟨⟨hy,_⟩,ht,hu⟩
    refine ⟨fun j => ?_,by linarith⟩
    refine i.succAboveCases ?_ (fun k => ?_) j <;> simp [ins,ht,hy]

theorem top_mem (i : Fin (n+1)) : MapsTo (top i) (simplex n) (simplex (n+1)) :=
  fun y hy => (ins_mem i y _).mpr ⟨hy,slack_nonneg hy,le_rfl⟩

theorem bottom_mem (i : Fin (n+1)) : MapsTo (bottom i) (simplex n) (simplex (n+1)) :=
  fun y hy => (ins_mem i y _).mpr ⟨hy,le_rfl,slack_nonneg hy⟩

theorem frame_apply (i j : Fin n) : frame n i j = if i = j then 1 else 0 := by
  simp [frame,Pi.basisFun_apply,Pi.single_apply,eq_comm]

theorem ins_eq (i : Fin (n+1)) (y : RealSpace n) (t : ℝ) :
    ins i y t = t • frame (n+1) i + bottom i y := by
  ext j
  refine i.succAboveCases ?_ (fun k => ?_) j <;> simp [ins,bottom,frame_apply]

theorem ins_deriv (i : Fin (n+1)) (y : RealSpace n) (t : ℝ) :
    HasDerivAt (ins i y) (frame (n+1) i) t := by
  rw [funext (ins_eq i y)]
  simpa only [one_smul] using ((hasDerivAt_id' t).smul_const (frame (n+1) i)).add_const (bottom i y)

theorem ins_lipschitz (i : Fin (n+1)) (y : RealSpace n) :
    LipschitzWith ‖frame (n+1) i‖₊ (ins i y) := by
  refine LipschitzWith.of_dist_le_mul (fun x z => ?_)
  rw [dist_eq_norm,ins_eq,ins_eq,add_sub_add_right_eq_sub,← sub_smul,norm_smul,
    dist_eq_norm,coe_nnnorm,mul_comm]

end SharpPeriods.Stokes
