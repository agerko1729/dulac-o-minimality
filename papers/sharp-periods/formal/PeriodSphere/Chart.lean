module

public import PeriodCycles.Integral

@[expose] public section

/-!
# Signed orthant parametrizations of the real sphere
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Sphere

open SharpLN.LN Set MeasureTheory Boxes Cycles Cycles.Chains Cycles.Transport
open scoped Classical Topology

variable {n : ℕ}

def sphere (n : ℕ) := {y : RealSpace (n+1) | ∑ i, y i ^ 2 = 1}
abbrev Orthant (n : ℕ) := Fin (n+1) → Bool

def unit (s : Bool) : ℝ := if s then 1 else -1

@[simp] theorem unit_sq (s : Bool) : unit s ^ 2 = 1 := by cases s <;> norm_num [unit]

@[simp] theorem unit_flip (s : Bool) : unit (!s) = - unit s := by cases s <;> simp [unit]

def orthant (s : Orthant n) (u : RealSpace (n+1)) : RealSpace (n+1) :=
  fun i => unit (s i) * Real.sqrt (u i)

theorem orthant_sq (s : Orthant n) (u : RealSpace (n+1)) {i : Fin (n+1)} (hi : 0 ≤ u i) :
    orthant s u i ^ 2 = u i := by rw [orthant,mul_pow,unit_sq,one_mul,Real.sq_sqrt hi]

theorem orthant_continuous (s : Orthant n) : Continuous (orthant s) :=
  continuous_pi (fun i => continuous_const.mul ((continuous_apply i).sqrt))

theorem orthant_mem (s : Orthant n) (x : Delta n) : orthant s (coordinates n x) ∈ sphere n := by
  change ∑ i, _ = 1
  exact (Finset.sum_congr rfl (fun i _ => orthant_sq s _ (x.weights_nonneg i))).trans x.total_of_fintype

def chart (s : Orthant n) : Simp (sphere n) n :=
  ⟨fun x => ⟨orthant s (coordinates n x),orthant_mem _ _⟩,
    ((orthant_continuous s).comp (coordinates n).continuous).subtype_mk _⟩

theorem unit_abs (x : ℝ) : unit (decide (0 ≤ x)) * |x| = x := by
  by_cases h : 0 ≤ x
  · simp [unit,h,abs_of_nonneg h]
  simp [unit,h,abs_of_neg (lt_of_not_ge h)]

theorem chart_onto (y : sphere n) : ∃ s x, chart s x = y := by
  let u := fun i => y.val i ^ 2
  let x := baryPoint u (fun i => sq_nonneg _) y.property
  refine ⟨fun i => decide (0 ≤ y.val i),x,Subtype.ext ?_⟩
  funext i
  change unit (decide (0 ≤ y.val i)) * Real.sqrt (x.weights i) = _
  rw [show x.weights i = y.val i ^ 2 from bary_weights _ _ _ _,Real.sqrt_sq_eq_abs,unit_abs]

theorem compact (n : ℕ) : IsCompact (sphere n) := by
  have he : sphere n = ⋃ s : Orthant n, range ((incl (sphere n)).comp (chart s)) := by
    ext y
    constructor
    · intro hy
      obtain ⟨s,x,hx⟩ := chart_onto ⟨y,hy⟩
      exact mem_iUnion_of_mem s ⟨x,congrArg Subtype.val hx⟩
    · intro hy
      obtain ⟨s,x,rfl⟩ := mem_iUnion.mp hy
      exact (chart s x).property
  rw [he]
  exact isCompact_iUnion (fun _ => isCompact_range (ContinuousMap.continuous _))
end SharpPeriods.Sphere
