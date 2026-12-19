module

public import PeriodIntrinsic.Open

@[expose] public section

/-!
# Evaluating coordinate differentials along a test map
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Intrinsic

open scoped BigOperators

open SharpLN.LN SharpPeriods.Boxes SharpPeriods.Cycles Set Filter Stokes Forms

open scoped Topology

variable {a m n k : ℕ} {t : RealSpace a} {S : Set (RealSpace m)}

theorem Chart.Extension.composed_smooth {A : Chart a n m} {f : Test S k} (h : A.Extension t S f.atPoint) :
    ContDiffAt ℝ 2 (A.surface t ∘ f.map) f.point := by
  have h' : ContDiffAt ℝ 2 h.lift (f.map f.point) := h.smooth
  exact (h'.comp f.point (f.smooth.of_le le_top)).congr_of_eventuallyEq (h.eq f rfl).symm

namespace ListChart

variable (A : ListChart a n m)

def coordinatesAt (t : RealSpace a) (y : RealSpace m) := A.coord (Fin.append t y)

def coefficientsAt (t : RealSpace a) (y : RealSpace m) := A.coeff (Fin.append (Fin.append t y) (A.coordinatesAt t y))

theorem coordinate_eq (t : RealSpace a) (y : RealSpace m) :
    A.projection (A.chart.surface t y) = A.coordinatesAt t y := by
  change initial (Fin.append _ _) = _
  rw [initial_append]
  rfl

theorem coefficient_eq (t : RealSpace a) (y : RealSpace m) :
    suffix (A.chart.surface t y) = A.coefficientsAt t y := by
  change suffix (Fin.append _ _) = _
  rw [suffix_append]
  rfl

/-- Only the independent coordinates along the fiber are differentiated. -/
theorem value_eq (f : Test S k) (h : A.chart.Extension t S f.atPoint) (v : Fin n → RealSpace k) :
    A.chart.value t f v = ∑ i, A.coefficientsAt t f.atPoint i •
      A.tensors i (fderiv ℝ (A.coordinatesAt t ∘ f.map) f.point ∘ v) := by
  let g : RealSpace k → RealSpace (A.coordinates+A.terms) := A.chart.surface t ∘ f.map
  have he : A.projection ∘ g = A.coordinatesAt t ∘ f.map := funext fun y => A.coordinate_eq _ _
  have hd : fderiv ℝ (A.coordinatesAt t ∘ f.map) f.point = A.projection.comp (fderiv ℝ g f.point) := by
    rw [← he]
    exact (A.projection.hasFDerivAt.comp f.point (h.composed_smooth.differentiableAt (by simp)).hasFDerivAt).fderiv
  refine (A.field_eq (g f.point) (fderiv ℝ g f.point ∘ v)).trans ?_
  have ht : suffix (g f.point) = A.coefficientsAt t f.atPoint := A.coefficient_eq _ _
  rw [ht,hd]
  rfl

end ListChart

end SharpPeriods.Intrinsic
