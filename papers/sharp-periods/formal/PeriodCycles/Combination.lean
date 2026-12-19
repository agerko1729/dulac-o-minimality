module

public import PeriodCycles.Bounds
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

/-!
# Graphs of complex linear combinations

Complex weights are unrestricted. The two real graphs of
each simplex integral are used once, even when the class
has a long chain of representatives.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Cycles

open SharpLN.LN Set MeasureTheory Boxes Volumes

variable {k m N F D : ℕ} {U : Set (RealSpace k)} {ι : Type*} [Fintype ι]

/-- The real components of a complex scalar. -/
def coord : Fin 2 → ℂ →L[ℝ] ℝ := ![Complex.reCLM,Complex.imCLM]

def axis : Fin 2 → ℂ := ![1,Complex.I]

theorem expand (z : ℂ) : z = ∑ i, coord i z • axis i := by
  simp [coord,axis,Fin.sum_univ_two,Complex.real_smul]

theorem scalar_mul (L : ℂ →L[ℝ] ℝ) (w z : ℂ) :
    L (w*z) = ∑ i, L (w * axis i) * coord i z := by
  conv_lhs => rw [expand z,Finset.mul_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_smul_comm,map_smul,smul_eq_mul,mul_comm]

theorem combination_cost (g : ι → RealSpace k → ℂ)
    (h : ∀ i s, GraphOn U (fun t (_ : Fin 1) => coord s (g i t)) F D)
    (w : ι → ℂ) (out : Fin m → ℂ →L[ℝ] ℝ) :
    GraphOn U (fun t r => out r (∑ i, w i * g i t))
      (F + (m + k + Fintype.card ι * 2)) (Fintype.card ι * 2 * (D+2) + 2) := by
  let M (i : ι × Fin 2) r (_ : Fin 1) := out r (w i.1 * axis i.2)
  let v (i : ι × Fin 2) t (_ : Fin 1) := coord i.2 (g i.1 t)
  have he : (fun t r => out r (∑ i, w i * g i t)) =
      (fun t => weighted M (fun i => v i t)) := by
    funext t r
    simp only [weighted,M,v,Fintype.sum_prod_type,Fin.sum_univ_one,map_sum]
    exact Finset.sum_congr rfl fun i _ => scalar_mul (out r) (w i) (g i t)
  rw [he]
  simpa only [Fintype.card_prod,Fintype.card_fin,mul_one] using
    weighted_cost M v (fun i => h i.1 i.2)

/-- The ambient space and the dimension may vary, as happens
for top forms and forms on the boundary. -/
structure Moment (U : Set (RealSpace k)) (N : ℕ) where
  dim : ℕ
  ambient : ℕ
  dim_le : dim ≤ N
  ambient_le : ambient ≤ N
  chart : Family U dim ambient N ℂ
  coefficients : ∀ s, chart.Coefficients (coord s) N

def Moment.value (G : Moment U N) := G.chart.value

theorem moment_cost (G : ι → Moment U N) (w : ι → ℂ) (out : Fin m → ℂ →L[ℝ] ℝ)
    (hk : k ≤ N) {P : ℕ → ℕ} (hP : IntegralBound P) :
    GraphOn U (fun t r => out r (∑ i, w i * (G i).value t))
      (simplexCost P N + (m + k + Fintype.card ι * 2))
      (Fintype.card ι * 2 * (simplexCost P N + 2) + 2) :=
  combination_cost (fun i => (G i).value) (fun i s =>
    (G i).chart.cost ((G i).coefficients s) hk (G i).dim_le (G i).ambient_le hP) w out

end SharpPeriods.Cycles
