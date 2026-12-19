module

public import PeriodTriangulation.Grid
public import PeriodTriangulation.Minima
public import PeriodTriangulation.Syntax

@[expose] public section

/-!
# A tilted cylinder containing the unit cube

The coordinate change and its inverse are linear. By
testing the walls along with the other labels we can
trim the cylinder back to the original closed cube.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Triangulating

open SharpLN.LN Set MeasureTheory Boxes Cycles Cycles.Size
open Volumes hiding Fits

variable {n m D : ℕ}

def cube (n : ℕ) : Set (RealSpace n) := {x | ∀ i, x i ∈ line}

theorem cube_compact (n : ℕ) : IsCompact (cube n) := by
  have he : cube n = univ.pi (fun _ => line) := by
    ext
    simp only [cube,mem_pi,mem_ofPred_eq,mem_univ,true_implies]
  rw [he]
  exact isCompact_univ_pi (fun _ => isCompact_Icc)

theorem cube_closed (n : ℕ) : IsClosed (cube n) := (cube_compact n).isClosed

theorem cube_signs (n : ℕ) : Signs (cube n) (n*2) := by
  have h (i : Fin n) : Signs {z : RealSpace n | z i ∈ line} 2 :=
    (Tests.le (Rep.const _ _) (Rep.var i) le_rfl).inter (Tests.le (Rep.var i) (Rep.const _ _) le_rfl)
  simpa only [Fintype.card_fin,cube] using Tests.all h

abbrev Axis (m D : ℕ) := ↥(Directions.grid (m+1) D)

namespace Axis

variable (v : Axis m D)

theorem bounds (i : Fin (m+1)) : v.val i ∈ Icc 1 ((D : ℝ)+1) := Directions.grid_bounds v.2 i

def scale (D : ℕ) : ℝ := D+2

theorem scale_pos (D : ℕ) : 0 < scale D := by unfold scale; positivity

def base (D : ℕ) (x : RealSpace m) : RealSpace (m+1) := Fin.snoc (scale D • x) 0

def tilt (x : RealSpace m) (z : ℝ) := base D x + z • v.val

def high (y : RealSpace (m+1)) := y (Fin.last m) / v.val (Fin.last m)

def low (y : RealSpace (m+1)) (i : Fin m) :=
  (y i.castSucc - v.high y * v.val i.castSucc) / scale D

theorem final_pos : 0 < v.val (Fin.last m) := zero_lt_one.trans_le (v.bounds _).1

theorem tilt_cast (x : RealSpace m) (z : ℝ) (i : Fin m) :
    v.tilt x z i.castSucc = scale D * x i + z*v.val i.castSucc := by simp [tilt,base]

theorem tilt_last (x : RealSpace m) (z : ℝ) :
    v.tilt x z (Fin.last m) = z*v.val (Fin.last m) := by simp [tilt,base]

theorem high_tilt (x : RealSpace m) (z : ℝ) : v.high (v.tilt x z) = z := by
  simp [high,tilt_last,v.final_pos.ne']

theorem low_tilt (x : RealSpace m) (z : ℝ) : v.low (v.tilt x z) = x := by
  funext i
  simp [low,tilt_cast,high_tilt,(scale_pos D).ne']

theorem tilt_inverse (y : RealSpace (m+1)) : v.tilt (v.low y) (v.high y) = y := by
  funext i
  induction i using Fin.lastCases with
  | last => simp [tilt_last,high,v.final_pos.ne']
  | cast i => rw [tilt_cast,low,mul_div_cancel₀ _ (scale_pos D).ne',sub_add_cancel]

theorem high_mem {y : RealSpace (m+1)} (hy : y ∈ cube (m+1)) : v.high y ∈ line := by
  have h := (v.bounds (Fin.last m)).1
  have hy' := hy (Fin.last m)
  exact ⟨(le_div_iff₀ v.final_pos).mpr (by linarith [hy'.1]),(div_le_iff₀ v.final_pos).mpr (by linarith [hy'.2])⟩

theorem low_mem {y : RealSpace (m+1)} (hy : y ∈ cube (m+1)) : v.low y ∈ cube m := by
  intro i
  have h := v.bounds i.castSucc
  have hy' := hy i.castSucc
  have hz := v.high_mem hy
  have h₁ := mul_le_mul_of_nonneg_right hz.1 (zero_le_one.trans h.1)
  have h₂ := mul_le_mul_of_nonneg_right hz.2 (zero_le_one.trans h.1)
  exact ⟨(le_div_iff₀ (scale_pos D)).mpr (by unfold scale; linarith [hy'.1,h.2]),
    (div_le_iff₀ (scale_pos D)).mpr (by unfold scale; linarith [hy'.2,h.2])⟩

theorem continuous : Continuous (Function.uncurry v.tilt) := by
  apply continuous_pi
  intro i
  induction i using Fin.lastCases with
  | last => simp only [Function.uncurry,tilt_last]; fun_prop
  | cast i => simp only [Function.uncurry,tilt_cast]; fun_prop

theorem continuous_high : Continuous v.high := by unfold high; fun_prop

theorem continuous_low : Continuous v.low := by unfold low high; fun_prop

def homeo : RealSpace m × ℝ ≃ₜ RealSpace (m+1) where
  toFun := Function.uncurry v.tilt
  invFun y := (v.low y,v.high y)
  left_inv w := Prod.ext (v.low_tilt w.1 w.2) (v.high_tilt w.1 w.2)
  right_inv := v.tilt_inverse
  continuous_toFun := v.continuous
  continuous_invFun := v.continuous_low.prodMk v.continuous_high

theorem linear {u : RealSpace n → RealSpace m} {f : RealSpace n → ℝ}
    (hu : PolyMap u 1) (hf : Rep f 1) : PolyMap (fun z => v.tilt (u z) (f z)) 1 := by
  apply Tests.of_rep
  intro i
  have hg : Rep (fun z => f z * v.val i) 1 := hf.mul (Rep.const _ 0)
  induction i using Fin.lastCases with
  | last => simpa only [tilt_last] using hg
  | cast i =>
    simpa only [tilt_cast] using ((Rep.const (scale D) 0).mul (lin_comp (Rep.var i) hu)).add hg

end Axis


end SharpPeriods.Triangulating
