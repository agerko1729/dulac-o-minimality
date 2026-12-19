module

public import PeriodForms.Graph

@[expose] public section

/-!
# Differential forms specified by chart coordinates and lists of coefficients
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Intrinsic

open scoped BigOperators

open SharpLN.LN SharpPeriods.Boxes SharpPeriods.Cycles Set Volumes

variable {a n m : ℕ}

/-- The target of the chart records both the coordinates and the
coefficients. Differential monomials in the coordinate block are
constant tensors on this target. -/
structure Chart (a n m : ℕ) where
  width : ℕ
  source : Set (RealSpace (a+m))
  map : RealSpace (a+m) → RealSpace width
  constant : Form n width ℂ
  tensors : Fin width → Form n width ℂ

namespace Chart

variable (A : Chart a n m)

def patch (t : RealSpace a) := {y | Fin.append t y ∈ A.source}

def surface (t : RealSpace a) (y : RealSpace m) := A.map (Fin.append t y)

def field (z : RealSpace A.width) := A.constant + ∑ i, z i • A.tensors i

def form (z : RealSpace (a+A.width)) := A.field (suffix z)

theorem smooth : ContDiff ℝ 1 A.field := by
  apply ContDiff.add contDiff_const
  apply ContDiff.sum
  intro i _
  exact (contDiff_apply ℝ (fun _ => ℝ) i).smul
    (contDiff_const : ContDiff ℝ 1 (fun _ : RealSpace A.width => A.tensors i))

theorem coefficient (v : Fin n → RealSpace A.width) (L : ℂ →L[ℝ] ℝ) :
    Rep (fun z => L (A.form z v)) 1 := by
  have h := Rep.sum (fun j => Tests.scale (Rep.coordinate (Copy.right a A.width) j) (L (A.tensors j v)))
  have hh := (Rep.const (L (A.constant v)) 1).add h
  simpa only [form,field,ContinuousAlternatingMap.add_apply,ContinuousAlternatingMap.sum_apply,
    ContinuousAlternatingMap.smul_apply,map_add,map_sum,map_smul,smul_eq_mul,mul_comm] using hh

theorem graph (L : ℂ →L[ℝ] ℝ) : Signs (mapGraph univ (coefficients A.form L)) 6 := by
  have hp (i) : Rep (fun z => coefficients A.form L z i) 1 := A.coefficient _ L
  have hh := Forms.quotient_graph (u := coefficients A.form L) hp (Rep.const 1 1)
    (fun _ _ => (div_one _).symm)
  simpa using hh

end Chart

end SharpPeriods.Intrinsic
