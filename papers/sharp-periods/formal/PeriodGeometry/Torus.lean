module

public import Mathlib.Analysis.Complex.MeanValue
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.ContinuousMap.Units
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

@[expose] public section

/-!
# Iterated circle means

Averaging one angular variable of a continuous function on a
torus is a bounded linear operator on the space of such functions.
This lets us apply the one-dimensional Cauchy formula successively.
-/

noncomputable section

set_option autoImplicit false

open MeasureTheory

namespace SharpPeriods.PolyCauchy

abbrev Torus (n : ℕ) := Fin n → Circle

abbrev Functions (n : ℕ) := C(Torus n,ℂ)

variable {n : ℕ} (j : Fin n) (F : Functions n)

def rotate (t : ℝ) : Functions n :=
  ⟨fun u => F (Function.update u j (Circle.exp t)),by fun_prop⟩

theorem continuous_rotate : Continuous (rotate j F) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : ℝ × Torus n => F (Function.update p.2 j (Circle.exp p.1)))
  fun_prop

def mean : Functions n :=
  (2 * Real.pi)⁻¹ • ∫ t in 0..2 * Real.pi, rotate j F t

theorem mean_eval (u : Torus n) :
    mean j F u = (2 * Real.pi)⁻¹ • ∫ t in 0..2 * Real.pi, F (Function.update u j (Circle.exp t)) := by
  have h := (ContinuousMap.evalCLM ℝ u : Functions n →L[ℝ] ℂ).intervalIntegral_comp_comm
    ((continuous_rotate j F).intervalIntegrable (μ := volume) 0 (2 * Real.pi))
  exact congrArg (fun a : ℂ => (2 * Real.pi)⁻¹ • a) h.symm

theorem norm_mean : ‖mean j F‖ ≤ ‖F‖ := by
  have h : ‖∫ t in 0..2*Real.pi, rotate j F t‖ ≤ ‖F‖ * |2*Real.pi-0| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro t _
    exact ((rotate j F t).norm_le (norm_nonneg _)).mpr fun u => F.norm_coe_le_norm _
  have hp : 0 < 2*Real.pi := by positivity
  rw [sub_zero,abs_of_pos hp] at h
  rw [mean,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp)]
  exact (inv_mul_le_iff₀ hp).mpr (h.trans_eq (mul_comm _ _))

def linearMean : Functions n →ₗ[ℂ] Functions n where
  toFun := mean j
  map_add' F G := by
    have he (t) : rotate j (F+G) t = rotate j F t + rotate j G t := rfl
    simp_rw [mean,he]
    rw [intervalIntegral.integral_add ((continuous_rotate j F).intervalIntegrable _ _)
      ((continuous_rotate j G).intervalIntegrable _ _),smul_add]
  map_smul' c F := by
    have he (t) : rotate j (c • F) t = c • rotate j F t := rfl
    simp_rw [mean,he]
    rw [intervalIntegral.integral_smul,smul_comm, RingHom.id_apply]

def average : Functions n →L[ℂ] Functions n :=
  (linearMean j).mkContinuous 1 fun f => by
    rw [one_mul]
    exact norm_mean j f

theorem average_eval (u : Torus n) :
    average j F u = (2 * Real.pi)⁻¹ • ∫ t in 0..2 * Real.pi, F (Function.update u j (Circle.exp t)) :=
  mean_eval j F u

end SharpPeriods.PolyCauchy