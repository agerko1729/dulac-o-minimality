module

public import PeriodSphere.Complex

@[expose] public section

/-!
# Holomorphic coordinate wedges on real parameter spaces
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Sphere

open SharpLN.LN Set MeasureTheory Boxes Cycles Cycles.Chains Cycles.Transport
open scoped Classical Topology

variable {n m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The holomorphic coordinate volume form, viewed as a real
alternating form with complex values. -/
def determinant (n : ℕ) : CSpace n [⋀^Fin n]→L[ℝ] ℂ := by
  let T : CSpace n [⋀^Fin n]→ₗ[ℂ] ℂ := Matrix.detRowAlternating
  exact ⟨⟨T.toMultilinearMap.restrictScalars ℝ,continuous_id.matrix_det⟩,
    fun v _ _ he hn => T.map_eq_zero_of_eq v he hn⟩

variable (D : E →L[ℝ] CSpace m)

def wedge (A : CSpace m →L[ℂ] CSpace n) : E [⋀^Fin n]→L[ℝ] ℂ :=
  (determinant n).compContinuousLinearMap ((A.restrictScalars ℝ).comp D)

theorem wedge_eq (A : CSpace m →L[ℂ] CSpace n) (v : Fin n → E) :
    wedge D A v = (Matrix.of (fun i j => A (D (v i)) j)).det := rfl

def form (c : CSpace m → ℂ) (A : CSpace m →L[ℂ] CSpace n) (x : E) : E [⋀^Fin n]→L[ℝ] ℂ :=
  c (D x) • wedge D A

theorem form_apply (c : CSpace m → ℂ) (A : CSpace m →L[ℂ] CSpace n) (x : E) (v : Fin n → E) :
    form D c A x v = c (D x) * (Matrix.of (fun i j => A (D (v i)) j)).det := rfl

theorem form_smooth {c : CSpace m → ℂ} (h : ContDiff ℂ ⊤ c) (A : CSpace m →L[ℂ] CSpace n) :
    ContDiff ℝ ⊤ (form D c A) :=
  ((h.restrict_scalars ℝ).comp D.contDiff).smul contDiff_const

theorem form_derivative {c : CSpace m → ℂ} {x : E} (h : DifferentiableAt ℂ c (D x))
    (A : CSpace m →L[ℂ] CSpace n) (v : E) :
    fderiv ℝ (form D c A) x v = fderiv ℂ c (D x) (D v) • wedge D A := by
  have hd := (h.hasFDerivAt.restrictScalars ℝ).comp x D.hasFDerivAt
  have he := (hd.smul_const (wedge D A)).fderiv
  exact DFunLike.congr_fun he v
end SharpPeriods.Sphere
