module

public import PeriodFlat.Data
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

@[expose] public section

/-!
# Differentiating the cleared equations

We use differentiability of the coordinate derivatives. No
twice differentiable solution or flatness certificate is part
of the input.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Flat

open scoped BigOperators

open SharpPeriods.Connection Finset MvPolynomial Set Filter Transport

variable {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]


open scoped Topology

variable {x : Point n} {f g : Point n → ℝ}

theorem dir_mul (i : Fin n) (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    dir i (fun y => f y * g y) x = dir i f x * g x + f x * dir i g x := by
  unfold dir
  rw [fderiv_fun_mul hf hg]
  simp [mul_comm, add_comm]

omit [DecidableEq ι] in
theorem dir_sum (i : Fin n) (v : ι → Point n → ℝ) (hv : ∀ k, DifferentiableAt ℝ (v k) x) :
    dir i (fun z => ∑ k, v k z) x = ∑ k, dir i (v k) x := by
  unfold dir
  rw [fderiv_fun_sum (fun k _ => hv k)]
  simp

theorem fderiv_coords (u : Point n → ℝ) (z : Point n) :
    fderiv ℝ u z = ∑ i, dir i u z • (ContinuousLinearMap.proj i : Point n →L[ℝ] ℝ) := by
  ext v
  conv_lhs => rw [← Finset.univ_sum_single v, map_sum]
  simp only [_root_.sum_apply, _root_.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  unfold dir
  rw [mul_comm, ← smul_eq_mul, ← map_smul, ← Pi.single_smul, smul_eq_mul, mul_one]

theorem dir_comm (hf : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y)
    (h : ∀ i : Fin n, DifferentiableAt ℝ (dir i f) x) (i j : Fin n) :
    dir i (dir j f) x = dir j (dir i f) x := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x := by
    rw [funext (fderiv_coords f)]
    exact DifferentiableAt.fun_sum (fun k _ => (h k).smul_const _)
  have he (i j : Fin n) : dir i (dir j f) x =
      fderiv ℝ (fderiv ℝ f) x (Pi.single i 1) (Pi.single j 1) := by
    let L := ContinuousLinearMap.apply ℝ ℝ (Pi.single j 1 : Point n)
    change fderiv ℝ (L ∘ fderiv ℝ f) x _ = _
    rw [(L.hasFDerivAt.comp x hd.hasFDerivAt).fderiv]
    rfl
  rw [he, he]
  exact second_derivative_symmetric_of_eventually (hf.mono (fun _ h => h.hasFDerivAt))
    hd.hasFDerivAt _ _

end SharpPeriods.Flat
