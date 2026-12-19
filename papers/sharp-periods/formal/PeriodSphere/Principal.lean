module

public import PeriodSphere.Complex
public import Mathlib.Analysis.Complex.SqrtDeriv

@[expose] public section

/-!
# The branch selected by a positive real part
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Sphere

open SharpLN.LN Set MeasureTheory Boxes Cycles Cycles.Chains Cycles.Transport
open scoped Classical Topology

variable {d z : ℂ}

def root (d : ℂ) := (Complex.sqrt d)⁻¹

theorem sqrt_sq (d : ℂ) : (Complex.sqrt d)^2 = d := Complex.cpow_ofNat_inv_pow _ 2

theorem sqrt_positive (h : 0 < d.re) : 0 < (Complex.sqrt d).re := by
  rw [Complex.sqrt,Complex.cpow_inv_two_re]
  positivity

theorem positive_ne (h : 0 < z.re) : z ≠ 0 := by
  intro he
  simp [he] at h

theorem root_positive (h : 0 < d.re) : 0 < (root d).re := by
  rw [root,Complex.inv_re]
  exact div_pos (sqrt_positive h) (Complex.normSq_pos.mpr (positive_ne (sqrt_positive h)))

theorem root_eqn (h : 0 < d.re) : (root d)^2 * d = 1 := by
  rw [root,inv_pow,sqrt_sq,inv_mul_cancel₀ (positive_ne h)]

theorem root_unique (h : 0 < d.re) : 0 < z.re ∧ z^2 * d = 1 ↔ z = root d := by
  constructor
  · rintro ⟨hz,he⟩
    have hh := mul_right_cancel₀ (positive_ne h) (he.trans (root_eqn h).symm)
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hh with eq|eq
    · exact eq
    rw [eq,Complex.neg_re] at hz
    exact (not_lt_of_ge (neg_nonpos.mpr (root_positive h).le) hz).elim
  · rintro rfl
    exact ⟨root_positive h,root_eqn h⟩

theorem root_real {x : ℝ} (h : 0 < x) : root (x : ℂ) = ((Real.sqrt x)⁻¹ : ℝ) := by
  symm
  refine (root_unique (d := (x : ℂ)) h).mp ⟨inv_pos.mpr (Real.sqrt_pos.mpr h),?_⟩
  rw [← Complex.ofReal_pow,← Complex.ofReal_mul,inv_pow,Real.sq_sqrt h.le,inv_mul_cancel₀ h.ne',Complex.ofReal_one]

theorem root_continuous (h : 0 < d.re) : ContinuousAt root d :=
  (Complex.continuousAt_sqrt (Or.inl h.le)).inv₀ (positive_ne (sqrt_positive h))

theorem root_holomorphic (h : 0 < d.re) : DifferentiableAt ℂ root d :=
  (Complex.differentiableAt_sqrt (Or.inl h)).inv (positive_ne (sqrt_positive h))
end SharpPeriods.Sphere
