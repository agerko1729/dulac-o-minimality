module

public import PeriodBridge.Extension

@[expose] public section

/-!
# Flatness on the whole complex principal open

Evaluation of the polynomial covariant derivative gives the
derivative of the rational matrix plus the connection term,
after multiplication by the square of the denominator.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Bridge

open scoped BigOperators

open SharpLN.LN SharpPeriods.AlgebraicChart SharpPeriods.Boxes Set MvPolynomial Matrix SharpPeriods.Horizontal SharpPeriods.Exponential

variable {n r : ℕ} (D : Data n r) {z : Space n} (hz : z ∈ base D)

theorem fraction_rule (p h : RPoly n) (hn : atComplex z h ≠ 0) (j : Fin n) :
    direction j (fun y => atComplex y p / atComplex y h) z =
      (atComplex z h * atComplex z (pderiv j p) -
        atComplex z (pderiv j h) * atComplex z p) / (atComplex z h)^2 := by
  let f := fun y => eval y (extend n p)
  let g := fun y => eval y (extend n h)
  have hg : g z ≠ 0 := hn
  have hf := (eval_analytic (extend n p) z)
  have hh := (eval_analytic (extend n h) z)
  have hs := (slice_deriv hf.differentiableAt j).div (slice_deriv hh.differentiableAt j)
    (by simpa only [Function.update_eq_self] using hg)
  have hd := direction_eq_of_slice (hf.div hh hg).differentiableAt j hs
  change direction j (f/g) z = _
  rw [hd]
  simp only [direction_eval, extend_deriv, atComplex, RingHom.comp_apply, Function.update_eq_self]
  ring

include hz in
theorem matrix_rule (i j : Fin n) :
    dm i (left D j) z = ((atComplex z D.den)^2)⁻¹ •
      (atMatrix z (D.den • Flat.pd i (D.num j) - pderiv i D.den • D.num j)) := by
  rw [map_sub, atMatrix_scale, atMatrix_scale]
  ext a b
  change direction i (fun x => atComplex x (D.num j a b) / atComplex x D.den) z = _
  rw [fraction_rule _ _ hz]
  simp only [Matrix.smul_apply, Matrix.sub_apply, atMatrix_apply, Flat.pd, Matrix.map_apply,
    smul_eq_mul, div_eq_inv_mul]

include hz in
theorem cov_rule (i j : Fin n) :
    dm i (left D j) z + left D j z * left D i z =
      ((atComplex z D.den)^2)⁻¹ • atMatrix z (D.cov i (D.num j)) := by
  rw [matrix_rule D hz, left_eq, left_eq, Flat.Data.cov, map_add, map_mul, smul_add,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, pow_two, _root_.mul_inv_rev]

theorem flat (h : D.ZeroCurvature) : Horizontal.Flat (left D) (base D) := by
  intro z hz i j
  rw [cov_rule D hz, cov_rule D hz, sub_eq_zero.mp (h i j)]

def ordinary (h : D.ZeroCurvature) : Ordinary n r :=
  ⟨base D, base_open D, left D, holomorphic D, flat D h⟩

end SharpPeriods.Bridge
