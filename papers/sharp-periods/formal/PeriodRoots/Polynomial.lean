module

public import PeriodRoots.Complex
public import PeriodRoots.Vary

@[expose] public section

/-!
# Differentiating polynomial labels by their coefficients
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Roots

open scoped BigOperators

open SharpLN.LN SharpPeriods.Exponential Finset Connection MvPolynomial

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x t : E}
  {m d q : ℕ} {P Q : E → CP m} {a b : CP m}

theorem Varies.unique (h : Varies x t P a) (g : Varies x t Q b)
    (eq : P =ᶠ[nhds x] Q) : a = b := by
  apply MvPolynomial.funext
  intro w
  let L : CP m →ₗ[ℂ] ℂ := (aeval w).toLinearMap
  have h₁ := (h (fun _ => L) (fun _ => differentiableAt_const _)).2
  have h₂ := (g (fun _ => L) (fun _ => differentiableAt_const _)).2
  have he : (fun y => L (P y)) =ᶠ[nhds x] (fun y => L (Q y)) :=
    eq.mono (fun y hy => congrArg L hy)
  simp only [dot,fderiv_const_apply,_root_.zero_apply,add_zero] at h₁ h₂
  rw [he.fderiv_eq,h₂] at h₁
  exact h₁.symm

theorem up_deriv (p : RP m) (j : Fin m) :
    up m (pderiv j p) = pderiv j (up m p) := by
  ext e
  simp [up,coeff_map,coeff_pderiv]

theorem dot_apply {ι A : Type} [Fintype ι] [NormedAddCommGroup A] [NormedSpace ℝ A]
    {f : E → ι → A} (h : DifferentiableAt ℝ f x) (i : ι) :
    fderiv ℝ (fun y => f y i) x t = fderiv ℝ f x t i := by
  rw [fderiv_apply h]
  rfl

theorem up_monomial (i : Fin m →₀ ℕ) (c : ℝ) :
    up m (monomial i c) = (c : ℂ) • monomial i 1 := by
  simp [up,smul_monomial]

theorem Varies.poly {F : E → Coeffs m d q} (h : DifferentiableAt ℝ F x) (j : Fin q) :
    Varies x t (fun y => up m (Connection.poly (F y) j))
      (up m (Connection.poly (fderiv ℝ F x t) j)) := by
  simp only [Connection.poly,map_sum,up_monomial]
  apply Varies.sum
  intro i _
  have hj := differentiableAt_pi.mp h j
  have hi := differentiableAt_pi.mp hj i
  let g := fun y => (F y j i : ℂ)
  have hg : DifferentiableAt ℝ g x := Complex.ofRealCLM.differentiableAt.comp x hi
  have he : dot g x t = ↑(fderiv ℝ F x t j i) := by
    unfold dot
    change fderiv ℝ (Complex.ofRealCLM ∘ (fun y => F y j i)) x t = _
    rw [fderiv_comp x Complex.ofRealCLM.differentiableAt hi,Complex.ofRealCLM.fderiv,
      ContinuousLinearMap.comp_apply,dot_apply hj,dot_apply h]
    rfl
  rw [← he]
  exact Varies.scale x t _ hg

end SharpPeriods.Roots
