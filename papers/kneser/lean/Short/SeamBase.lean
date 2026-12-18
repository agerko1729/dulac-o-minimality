import Short.KneserGeometry
import Short.SeedKernel
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Cauchy kernels for the two sides of the initial region. -/
noncomputable section
namespace Short.Kneser.Seam
open Complex Set

def u (L : ℂ) (t : ℝ) : ℂ := ⟨L.re, t⟩
def interiorTile (L : ℂ) : Set ℂ := {z | L.re < z.re ∧ ‖z‖ < ‖L‖}
def K (z w : ℂ) : ℂ := -Seed.H (z - w) + (exp w - z)⁻¹ + exp z / (exp z - w)
def avg (L : ℂ) (f : ℝ → ℂ) : ℂ := (↑(2 * Real.pi) : ℂ)⁻¹ * ∫ t in -L.im..L.im, f t
def op (L : ℂ) (h : ℂ → ℂ) (w : ℂ) : ℂ := avg L (fun t => h (u L t) * K (u L t) w)
def transform (L : ℂ) (h : ℂ → ℂ) (z : ℂ) : ℂ :=
  avg L (fun t => h (u L t) * ((u L t - z)⁻¹ + exp (u L t) / (exp (u L t) - z)))

@[simp] theorem u_re (L : ℂ) (t : ℝ) : (u L t).re = L.re := rfl
@[simp] theorem u_im (L : ℂ) (t : ℝ) : (u L t).im = t := rfl
theorem u_eq (L : ℂ) (t : ℝ) : u L t = ↑L.re + ↑t * I := by
  apply Complex.ext <;> simp

theorem u_cont (L : ℂ) : Continuous (u L) := by
  change Continuous (fun t => u L t)
  simp only [u_eq]
  fun_prop

theorem H_eq' {z w : ℂ} (hw : exp z ≠ exp w) :
    Seed.H (z-w) = exp z / (exp z - exp w) - (z-w)⁻¹ := by
  let v := z-w
  have hv : v ≠ 0 := sub_ne_zero.mpr (fun h => hw (congrArg exp h))
  have h : exp z = exp v * exp w := by rw [← exp_add, sub_add_cancel]
  have he : exp z - exp w = v * Seed.S v * exp w := by rw [h, Seed.S_eq]; ring
  have hs : Seed.S v ≠ 0 := by
    intro hn
    rw [hn, mul_zero, zero_mul] at he
    exact hw (sub_eq_zero.mp he)
  symm
  change exp z / (exp z - exp w) - v⁻¹ = 1 - Seed.G v / Seed.S v
  rw [he, h, mul_div_mul_right _ _ (exp_ne_zero w)]
  field_simp
  linear_combination -(Seed.S_eq v) + Seed.G_eq v

theorem exp_one_strip {v : ℂ} (hv : |v.im| < 2 * Real.pi) (he : exp v = 1) : v = 0 := by
  let z := (1/2 : ℝ) • v
  have h : exp z = exp (-z) := by
    have hz : z = v + -z := by dsimp [z]; push_cast; ring
    nth_rw 1 [hz]
    rw [exp_add, he, one_mul]
  obtain ⟨hl,hu⟩ := abs_lt.mp hv
  have hz' : -Real.pi < z.im ∧ z.im < Real.pi := by
    simp only [z, smul_im, smul_eq_mul]; constructor <;> linarith
  have heq := congrArg log h
  rw [log_exp hz'.1 hz'.2.le, log_exp (by simp only [neg_im]; linarith [hz'.2])
    (by simp only [neg_im]; linarith [hz'.1])] at heq
  simp only [z, real_smul] at heq
  push_cast at heq
  linear_combination heq

theorem S_nonzero {v : ℂ} (hv : |v.im| < 2 * Real.pi) : Seed.S v ≠ 0 := by
  intro h
  have he := Seed.S_eq v
  rw [h, mul_zero] at he
  rw [exp_one_strip hv (sub_eq_zero.mp he.symm), Seed.S_zero] at h
  exact one_ne_zero h

theorem H_an {v : ℂ} (hv : |v.im| < 2 * Real.pi) : AnalyticAt ℂ Seed.H v :=
  analyticAt_const.sub ((Seed.diff_G.analyticAt v).div (Seed.diff_S.analyticAt v) (S_nonzero hv))

end Short.Kneser.Seam
