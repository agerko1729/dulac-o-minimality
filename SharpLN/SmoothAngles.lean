module

public import SharpLN.CoordinateMinors
public import SharpLN.OrdinaryCosts
import Mathlib.LinearAlgebra.Matrix.Adjugate

@[expose] public section

/-!
# A quantitative angle from a nearly largest minor

Cramer's rule bounds every remaining coordinate by the selected
ones. The first rows of the matrix are constraints. Their
contributions vanish on the tangent space.
-/

namespace SharpLN.SmoothSA

open Matrix Minors FiberDescent Ordinary
open scoped Matrix

noncomputable section

set_option autoImplicit false

variable {q r k B : ℕ}

theorem projection_contract {s : Fin k → Fin q} (hs : Function.Injective s) (x : E q) :
    ‖projection s x‖ ≤ ‖x‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [EuclideanSpace.real_norm_sq_eq, projection_apply]
  calc
    _ = ∑ i ∈ Finset.univ.image s, (x i)^2 := by rw [Finset.sum_image hs.injOn]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)

theorem row_bound (A : Matrix (Fin r ⊕ Fin k) (Fin r ⊕ Fin k) ℝ)
    (b w : Fin r ⊕ Fin k → ℝ) (z : E k)
    (hA : A.det ≠ 0) (hw : A.mulVec w = Sum.elim (0 : Fin r → ℝ) (fun i => z i))
    (hm : ∀ i, |(A.updateRow (.inr i) b).det| ≤ 2 * |A.det|) :
    (b ⬝ᵥ w)^2 ≤ (4*k : ℝ) * ‖z‖^2 := by
  let c := Aᵀ.cramer b
  have hc : c ᵥ* A = A.det • b := by
    rw [← mulVec_transpose, mulVec_cramer, det_transpose]
  have he : A.det * (b ⬝ᵥ w) = ∑ i, c (.inr i) * z i := by
    change A.det • (b ⬝ᵥ w) = _
    rw [← smul_dotProduct, ← hc, ← dotProduct_mulVec, hw]
    simp [dotProduct, Fintype.sum_sum_type]
  have h' (i : Fin k) : c (.inr i)^2 ≤ 4 * A.det^2 := by
    have hi := (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr (hm i)
    unfold c
    rw [cramer_transpose_apply]
    rw [mul_pow, sq_abs, sq_abs] at hi
    norm_num at hi
    exact hi
  have hd : ∑ i : Fin k, c (.inr i)^2 ≤ k * (4 * A.det^2) := by
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => h' i)
  apply le_of_mul_le_mul_left _ (sq_pos_of_ne_zero hA)
  rw [← mul_pow, he]
  calc
    _ ≤ (∑ i : Fin k, c (.inr i)^2) * (∑ i, (z i)^2) := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ ≤ k * (4 * A.det^2) * ‖z‖^2 := by
      rw [← EuclideanSpace.real_norm_sq_eq]
      exact mul_le_mul_of_nonneg_right hd (sq_nonneg _)
    _ = _ := by ring

private theorem double_le (n : ℕ) : 2*n ≤ 2^n := by
  cases n with
  | zero => decide
  | succ n =>
    rw [pow_succ, mul_comm (2^n)]
    exact Nat.mul_le_mul_left 2 Nat.lt_two_pow_self

theorem angle_bound (hk : k ≤ q) (hq : q ≤ 2*B) (u : E q) (z : E k)
    (h : ∀ i, (u i)^2 ≤ (4*k : ℝ) * ‖z‖^2) :
    inclination B * ‖u‖ ≤ ‖z‖ := by
  have hd : 0 < denominator B := by unfold denominator; positivity
  have hq' : 2*(q : ℝ) ≤ denominator B := by
    exact_mod_cast (double_le q).trans (Nat.pow_le_pow_right (by omega) hq)
  have hk' : (k : ℝ) ≤ q := by exact_mod_cast hk
  have hs : ‖u‖ ≤ 2*q*‖z‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [EuclideanSpace.real_norm_sq_eq]
    calc
      _ ≤ ∑ _i : Fin q, (4*k : ℝ) * ‖z‖^2 := Finset.sum_le_sum fun i _ => h i
      _ = q * (4*k * ‖z‖^2) := by simp
      _ ≤ q * (4*q * ‖z‖^2) := by gcongr
      _ = _ := by ring
  rw [inclination, one_div_mul_eq_div, div_le_iff₀ (Nat.cast_pos.mpr hd), mul_comm ‖z‖]
  exact hs.trans (mul_le_mul_of_nonneg_right hq' (norm_nonneg _))

end
end SharpLN.SmoothSA
