module

public import SharpLN.Orientation
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Signs from ordered cuts and ordered rays

Changing one ray gives the Cramer coefficient. Appending
a cut and a ray gives the determinant times the inward
derivative in the direction of the new ray.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN.FiberDescent.Degree

open Set Filter Function
open scoped Topology Matrix

noncomputable section

abbrev Params (j : ℕ) := Fin j → ℝ

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}

def axis (i : Fin n) : Params n := Pi.single i 1

def cutMatrix (A : E →L[ℝ] Params n) (V : Params n →L[ℝ] E) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => A (V (axis j)) i

theorem coords (d : Params n) : ∑ j, d j • axis j = d := by
  ext i
  simp [Finset.sum_apply,axis,Pi.single_apply]

theorem matrix_sum (A : E →L[ℝ] Params n) (V : Params n →L[ℝ] E) (d : Params n) (i) :
    ∑ j, d j • cutMatrix A V i j = A (V d) i := by
  have h := congrArg (fun d => A (V d) i) (coords d)
  simpa only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,cutMatrix] using h

theorem nonzero (A : E →L[ℝ] Params n) (V : Params n →L[ℝ] E)
    (h : Injective (A.comp V)) : (cutMatrix A V).det ≠ 0 := by
  intro hz
  obtain ⟨d,hd,hm⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz
  apply hd
  apply h
  ext i
  have he := congrFun hm i
  simpa only [map_zero,ContinuousLinearMap.comp_apply,Matrix.mulVec,dotProduct,
    mul_comm (cutMatrix A V _ _),← smul_eq_mul,matrix_sum] using he

theorem replace_ray (A : E →L[ℝ] Params n) (V W : Params n →L[ℝ] E) (i : Fin n)
    (he : ∀ j ≠ i, W (axis j) = V (axis j)) (d : Params n) (hd : A (V d) = A (W (axis i))) :
    (cutMatrix A W).det = d i * (cutMatrix A V).det := by
  have h := Matrix.det_updateCol_sum (cutMatrix A V) i d
  simp only [matrix_sum,hd] at h
  have heq : (cutMatrix A V).updateCol i (A (W (axis i))) = cutMatrix A W := by
    ext j k
    by_cases hki : k = i
    · subst k
      simp [cutMatrix]
    · simp [cutMatrix,hki,he _ hki]
  rwa [heq] at h

theorem border (M : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) (d : Params (n+1))
    (hd : d (Fin.last n) = 1) (b : ℝ)
    (he : ∀ i, ∑ j, d j • M i j = Fin.snoc (α := fun _ => ℝ) 0 b i) :
    M.det = b * (M.submatrix Fin.castSucc Fin.castSucc).det := by
  let l := Fin.last n
  let A := M.updateCol l (Fin.snoc 0 b)
  have hA : A.det = M.det := by
    simpa only [he,hd,one_smul] using Matrix.det_updateCol_sum M (Fin.last n) d
  have hx : A.submatrix l.succAbove l.succAbove = M.submatrix Fin.castSucc Fin.castSucc := by
    ext i j
    simp [A,l]
  rw [← hA,Matrix.det_succ_column A l,Finset.sum_eq_single l]
  · rw [hx]
    simp [A,l,← two_mul,pow_mul]
  · intro i _ hi
    obtain ⟨k,rfl⟩ := Fin.exists_castSucc_eq.mpr hi
    simp [A,l]
  · simp

theorem append_ray (A : E →L[ℝ] Params n) (V : Params n →L[ℝ] E)
    (B : E →L[ℝ] Params (n+1)) (W : Params (n+1) →L[ℝ] E)
    (hA : ∀ x, Fin.init (B x) = A x) (hV : ∀ t, W (Fin.snoc t 0) = V t)
    (d : Params n) (hd : A (V d) = A (W (axis (Fin.last n)))) :
    (cutMatrix B W).det = B (W (axis (Fin.last n)) - V d) (Fin.last n) * (cutMatrix A V).det := by
  let l := Fin.last n
  have he (i : Fin n) : axis i.castSucc = Fin.snoc (axis i) 0 := by
    refine funext (Fin.lastCases ?_ fun j => ?_) <;> simp [axis,Pi.single_apply]
  have hm : (cutMatrix B W).submatrix Fin.castSucc Fin.castSucc = cutMatrix A V := by
    ext i j
    change B (W (axis j.castSucc)) i.castSucc = A (V (axis j)) i
    rw [he,hV]
    exact congrFun (hA _) i
  let r := axis l - Fin.snoc d 0
  rw [← hm]
  apply border _ r (by simp [r,l,axis])
  intro i
  rw [matrix_sum,show W r = W (axis l) - V d by unfold r; rw [map_sub,hV]]
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [l]
  · rw [Fin.snoc_castSucc]
    change Fin.init (B (W (axis l) - V d)) j = 0
    rw [hA,map_sub,hd,sub_self]
    rfl

end

end SharpLN.FiberDescent.Degree
