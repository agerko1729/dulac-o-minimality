module

public import PeriodCycles.Join
public import Mathlib.Analysis.Normed.Module.Basic

@[expose] public section

/-!
# Segments in a vector space and a standard simplex

The cone construction only uses joint continuity and
endpoint identities. Affine maps of simplices respect
these segments.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Cycles

open CategoryTheory Set Transport Convexity unitInterval

namespace Chains

class Segments (X : Type) [TopologicalSpace X] where
  segment : I → X → X → X
  continuous : Continuous (fun z : I × X × X => segment z.1 z.2.1 z.2.2)
  zero : ∀ x y, segment 0 x y = x
  one : ∀ x y, segment 1 x y = y

abbrev line {X : Type} [TopologicalSpace X] [Segments X] := Segments.segment (X := X)

variable {X E : Type} [TopologicalSpace X] [Segments X] [NormedAddCommGroup E] [NormedSpace ℝ E]

@[simp] theorem line_zero (a x : X) : line 0 a x = a := Segments.zero _ _

@[simp] theorem line_one (a x : X) : line 1 a x = x := Segments.one _ _

instance spaceSegments : Segments E where
  segment t a x := (1-t.val) • a + t.val • x
  continuous := by fun_prop
  zero _ _ := by simp
  one _ _ := by simp

theorem space_line (t : I) (x y : E) : line t x y = (1-t.val) • x + t.val • y := rfl

variable {n : ℕ}

def interpolate (t : I) (x y : Delta n) : Delta n :=
  baryPoint (fun j => (1-t.val)*x.weights j + t.val*y.weights j)
    (fun j => add_nonneg (mul_nonneg (sub_nonneg.mpr t.2.2) (x.weights_nonneg j))
      (mul_nonneg t.2.1 (y.weights_nonneg j)))
    (by simp [Finset.sum_add_distrib,← Finset.mul_sum])

instance (n : ℕ) : Segments (Delta n) where
  segment := interpolate
  continuous := by
    apply (StdSimplex.isEmbedding_toFun_comp_weights ℝ _).continuous_iff.mpr
    refine continuous_pi fun i => ?_
    change Continuous (fun z : I × Delta n × Delta n => (interpolate z.1 z.2.1 z.2.2).weights i)
    simp only [interpolate,bary_weights]
    have ht : Continuous (fun z : I × Delta n × Delta n => z.1.val) := continuous_subtype_val.comp continuous_fst
    exact ((continuous_const.sub ht).mul ((continuous_weights i).comp (continuous_fst.comp continuous_snd))).add
      (ht.mul ((continuous_weights i).comp (continuous_snd.comp continuous_snd)))
  zero _ _ := by ext; simp [interpolate]
  one _ _ := by ext; simp [interpolate]

@[simp] theorem simplex_line (t : I) (x y : Delta n) (j : Fin (n+1)) :
    (line t x y).weights j = (1-t.val)*x.weights j + t.val*y.weights j := by
  change (interpolate t x y).weights j = _
  simp only [interpolate,bary_weights]

end Chains

end SharpPeriods.Cycles
