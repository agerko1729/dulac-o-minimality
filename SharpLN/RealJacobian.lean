module

public import SharpLN.RegularGradient
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Strict derivatives and determinants with nonzero frame weights
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN.Morse

noncomputable section

open Function

variable {n : ℕ} {f : R n → ℝ} {x : R n}

theorem jet_linear (f : R n → ℝ) (x : R n) : fderiv ℝ f x = linear (jet f x) := by
  ext v
  conv_lhs => rw [← Finset.univ_sum_single v, map_sum]
  simp only [linear, sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, jet]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_comm, ← smul_eq_mul, ← map_smul, ← Pi.single_smul, smul_eq_mul, mul_one]

theorem strict_of_jet {U : Set (R n)} (hU : IsOpen U) (hx : x ∈ U)
    (hd : ∀ y ∈ U, DifferentiableAt ℝ f y) (hc : ContinuousAt (jet f) x) :
    HasStrictFDerivAt f (fderiv ℝ f x) x := by
  have ht : Continuous (linear (n := n)) := by unfold linear; fun_prop
  apply hasStrictFDerivAt_of_hasFDerivAt_of_continuousAt
  · filter_upwards [hU.mem_nhds hx] with y hy
    exact (hd y hy).hasFDerivAt
  · rw [show fderiv ℝ f = linear ∘ jet f from funext (jet_linear f)]
    exact ht.continuousAt.comp hc

private theorem mul_inj (s : R n) (hs : ∀ i, s i ≠ 0) : Injective (fun v : R n => s * v) := by
  intro v w h
  exact funext fun i => mul_left_cancel₀ (hs i) (congrFun h i)

private theorem mul_surj (s : R n) (hs : ∀ i, s i ≠ 0) : Surjective (fun v : R n => s * v) :=
  fun v => ⟨fun i => v i / s i, funext fun i => mul_div_cancel₀ _ (hs i)⟩

theorem determinant {Y : Type*} [AddCommGroup Y] [Module ℝ Y]
    (L : R n →ₗ[ℝ] Y) (C : Y →ₗ[ℝ] R n) (hC : Injective C)
    (M : Matrix (Fin n) (Fin n) ℝ) (s w : R n) (hs : ∀ i, s i ≠ 0) (hw : ∀ i, w i ≠ 0)
    (he : ∀ i j, s i * M i j = w j * C (L (Pi.single j 1)) i) : M.det ≠ 0 ↔ Injective L := by
  have ht (v : R n) : C (L (w*v)) = s * M.mulVec v := by
    funext i
    conv_lhs => rw [← Finset.univ_sum_single (w*v), map_sum, map_sum, Finset.sum_apply]
    simp only [Pi.mul_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [← mul_assoc, he]
    rw [show Pi.single j (w j * v j) = (w j * v j) • (Pi.single j 1 : R n) by
      rw [← Pi.single_smul, smul_eq_mul, mul_one], map_smul, map_smul]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  have hiff : Injective M.mulVec ↔ M.det ≠ 0 := by
    rw [Matrix.mulVec_injective_iff_isUnit, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  rw [← hiff]
  constructor
  · intro h u v he
    obtain ⟨a, rfl⟩ := mul_surj w hw u
    obtain ⟨b, rfl⟩ := mul_surj w hw v
    have hh := congrArg C he
    rw [ht, ht] at hh
    rw [h (mul_inj s hs hh)]
  · intro h u v he
    apply mul_inj w hw
    apply h
    apply hC
    rw [ht, ht, he]

end

end SharpLN.Morse
