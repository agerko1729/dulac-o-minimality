module

public import SharpLN.FiberDescent
import Mathlib.LinearAlgebra.Multilinear.Basic

/-!
# Domination of a Jacobian by a coordinate minor

The bound depends on the ambient differential but does not depend
on how a tangent plane is parametrized.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN.Minors

open FiberDescent

noncomputable section

variable {m k : ℕ}

/-- All ordered coordinate projections, possibly with repetitions. -/
def projection (s : Fin k → Fin m) : E m →L[ℝ] E k :=
  (EuclideanSpace.equiv (Fin k) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i => EuclideanSpace.proj (s i))

@[simp] theorem projection_apply (s : Fin k → Fin m) (x : E m) (i : Fin k) :
    projection s x i = x (s i) := rfl

def basis (k : ℕ) := (EuclideanSpace.basisFun (Fin k) ℝ).toBasis

def mat (U : E m →L[ℝ] E k) : Matrix (Fin k) (Fin m) ℝ :=
  LinearMap.toMatrix (basis m) (basis k) U.toLinearMap

theorem mat_apply (U : E m →L[ℝ] E k) (i : Fin k) (j : Fin m) :
    mat U i j = U (basis m j) i := by
  rw [mat, LinearMap.toMatrix_apply]
  rfl

theorem det_mat (U : E k →L[ℝ] E k) : (mat U).det = U.det :=
  LinearMap.det_toMatrix _ _

theorem mat_comp (U : E m →L[ℝ] E k) (V : E k →L[ℝ] E m) :
    mat (U.comp V) = mat U * mat V := by
  exact LinearMap.toMatrix_comp (basis k) (basis m) (basis k) _ _

/-- Expand the determinant by multilinearity in rows. -/
theorem rows (U : E m →L[ℝ] E k) (V : E k →L[ℝ] E m) :
    (U.comp V).det = ∑ s : Fin k → Fin m,
      (∏ i, mat U i (s i)) * ((projection s).comp V).det := by
  let A := (Matrix.detRowAlternating : (Fin k → ℝ) [⋀^Fin k]→ₗ[ℝ] ℝ).toMultilinearMap
  have he : mat (U.comp V) = (fun i => ∑ j, mat U i j • mat V j) := by
    rw [mat_comp]
    ext i t
    simp [Matrix.mul_apply, Finset.sum_apply]
  rw [← det_mat, he]
  change A (fun i => ∑ j, mat U i j • mat V j) = _
  rw [A.map_sum]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  rw [A.map_smul_univ, smul_eq_mul, ← det_mat]
  congr 1

def coeff (U : E m →L[ℝ] E k) : ℝ :=
  ∑ s : Fin k → Fin m, |∏ i, mat U i (s i)|

theorem coeff_cont : Continuous (coeff (m := m) (k := k)) := by
  unfold coeff
  simp_rw [mat_apply]
  fun_prop

theorem select (U : E m →L[ℝ] E k) (V : E k →L[ℝ] E m) {C : ℝ}
    (hC : coeff U < C) (hd : (U.comp V).det ≠ 0) :
    ∃ s : Fin k → Fin m, |(U.comp V).det| < C * |((projection s).comp V).det| := by
  by_contra! hn
  have hc : 0 < C := (Finset.sum_nonneg (fun _ _ => abs_nonneg _)).trans_lt hC
  have he : C * |(U.comp V).det| ≤ coeff U * |(U.comp V).det| := by
    conv_lhs => rw [rows]
    refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hc.le).trans ?_
    rw [Finset.mul_sum, coeff, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro s _
    rw [abs_mul, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hn s) (abs_nonneg _)
  exact (mul_lt_mul_of_pos_right hC (abs_pos.mpr hd)).not_ge he

end
end SharpLN.Minors
