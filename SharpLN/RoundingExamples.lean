module

public import SharpLN.FormatMinima

/-!
# Rounding examples

Deferring a ceiling can reduce a graph charge. Even with
recursive rounding, enlarging an annulus can reduce its
cell cost. The sharp theorem uses the enlarged cell charge.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN.LN.RoundingExamples

open SharpLN.LN
open SharpLN.LN.RecursiveFormat

theorem constant_charge (s : Convention) :
    charge s .nil (1/5) (fun _ => (1/2 : ℂ)) = 3 ∧
    OriginalCost.charge (1/2) (1/5) = 2 := by
  unfold charge OriginalCost.charge
  rw [Cell.extend,minimum_nil]
  norm_num
  rw [show ⌈(1/2 : ℝ)⌉₊ = 1 from (Nat.ceil_eq_iff (by decide)).mpr (by norm_num)]
  constructor <;> exact (Nat.ceil_eq_iff (by decide)).mpr (by norm_num)

def ringCell (l u : ℂ) : Cell 1 :=
  .snoc .nil (.annulus (fun _ => l) (fun _ => u))

theorem ringCost (l u : ℂ) (hl : 0 < ‖l‖) (hu : ‖l‖ < ‖u‖) (s : Convention) :
    cellMinimum s (ringCell l u) = 2 + (⌈‖l‖⌉₊ + ⌈‖u‖⌉₊) := by
  have hb : (ringCell l u).budget (2 + (⌈‖l‖⌉₊ + ⌈‖u‖⌉₊)) :=
    ⟨fun _ _ => ⟨hl,hu⟩,1,_,le_rfl,⟨_,_,fun _ _ => Nat.le_ceil _,fun _ _ => Nat.le_ceil _,le_rfl⟩,le_rfl⟩
  unfold ringCell at hb ⊢
  rw [cellMinimum_snoc hb,cellMinimum_nil,radiusMinimum,minimum_nil,minimum_nil]

theorem enlarged_cost (s : Convention) :
    cellMinimum s (ringCell (5/4) (3/2)) = 6 ∧
    cellMinimum s ((ringCell (5/4) (3/2)).extend (4/5)) = 5 := by
  have he : (ringCell (5/4) (3/2)).extend (4/5) = ringCell 1 (15/8) := by
    norm_num [ringCell,Cell.extend,Fiber.extend]
  rw [he]
  constructor
  · rw [ringCost _ _ (by norm_num) (by norm_num)]
    norm_num
    rw [show ⌈(5/4 : ℝ)⌉₊ = 2 from (Nat.ceil_eq_iff (by decide)).mpr (by norm_num),
      show ⌈(3/2 : ℝ)⌉₊ = 2 from (Nat.ceil_eq_iff (by decide)).mpr (by norm_num)]
  · rw [ringCost _ _ (by norm_num) (by norm_num)]
    norm_num
    rw [show ⌈(15/8 : ℝ)⌉₊ = 2 from (Nat.ceil_eq_iff (by decide)).mpr (by norm_num)]


end SharpLN.LN.RoundingExamples
