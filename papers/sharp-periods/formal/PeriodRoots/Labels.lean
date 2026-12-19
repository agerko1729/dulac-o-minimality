module

public import PeriodRoots.Divided
public import PeriodRoots.Moments

@[expose] public section

/-!
# The logarithmic rates for each polynomial label
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Roots

open scoped BigOperators

open SharpLN.LN SharpPeriods.Exponential Finset MvPolynomial SharpPeriods.Horizontal

variable {r d q : ℕ} (L : Fin r → Fin q)

def block (a : Fin q) := univ.filter (fun j => L j = a)

def labels (z : Space r) (c : Space q) (a : Fin q) :=
  C (c a) * factors z (block L a)

def rate (z v : Space r) (c w : Space q) (i : Fin r) (a : Fin q) :=
  C (w a / c a) * basis z i + ∑ j ∈ block L a, spread z v i j

theorem rate_sum (z v : Space r) (c w : Space q) (i : Fin r) :
    (∑ a, rate L z v c w i a) =
      C (∑ a, w a / c a) * basis z i + ∑ j, spread z v i j := by
  simp only [rate,Finset.sum_add_distrib,map_sum,Finset.sum_mul,block,sum_filter]
  rw [Finset.sum_comm]
  simp

theorem rate_eq (z v : Space r) (c w : Space q) (i : Fin r) (a : Fin q) (h : c a ≠ 0) :
    basis z i * (C (w a) * factors z (block L a) +
      progress z v (block L a) (v i) * C (c a)) =
      rate L z v c w i a * labels L z c a := by
  have h₁ : C (w a / c a) * C (c a) = (C (w a) : CP 1) := by
    rw [← map_mul,div_mul_cancel₀ _ h]
  have h₂ := progress_product z v (block L a) i
  unfold rate labels
  linear_combination (C (c a) : CP 1) * h₂ - basis z i * factors z (block L a) * h₁

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x t : E}
  {Z : E → Space r} {G : E → Space q} {F : E → Connection.Coeffs 1 d q}

def Represents (s : Connection.Coeffs 1 d q) (z : Space r) (c : Space q) : Prop :=
  ∀ a, up 1 (Connection.poly s a) = labels L z c a

variable (hF : DifferentiableAt ℝ F x) (hZ : DifferentiableAt ℝ Z x)
  (hG : DifferentiableAt ℝ G x) (he : ∀ᶠ y in nhds x, Represents L (F y) (Z y) (G y))

include hF hZ hG he in
theorem shifted_label (a : Fin q) (u : ℂ) :
    up 1 (Connection.poly (fderiv ℝ F x t) a) +
      C u * up 1 (pderiv 0 (Connection.poly (F x) a)) =
      C (fderiv ℝ G x t a) * factors (Z x) (block L a) +
        progress (Z x) (fderiv ℝ Z x t) (block L a) u * C (G x a) := by
  have hh := (Shifted.leading (u := u) (t := t) (differentiableAt_pi.mp hG a)).mul
    (Shifted.roots (block L a) u hZ)
  have hr := (Varies.poly (t := t) hF a).unique hh (he.mono fun _ h => h a)
  rw [up_deriv,he.self_of_nhds a]
  unfold labels
  rw [← dot_apply hG a]
  exact eq_sub_iff_add_eq.mp hr

include hF hZ hG he in
theorem lift_eq (hc : ∀ a, G x a ≠ 0) (i : Fin r) (a : Fin q) :
    basis (Z x) i * up 1 (Connection.poly (fderiv ℝ F x t) a) +
      (C (fderiv ℝ Z x t i) * basis (Z x) i) * up 1 (pderiv 0 (Connection.poly (F x) a)) =
      rate L (Z x) (fderiv ℝ Z x t) (G x) (fderiv ℝ G x t) i a *
        up 1 (Connection.poly (F x) a) := by
  rw [mul_comm (C _) (basis _ _),mul_assoc,← mul_add,shifted_label L hF hZ hG he,he.self_of_nhds a]
  exact rate_eq L _ _ _ _ i a (hc a)

end SharpPeriods.Roots
