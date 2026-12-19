module

public import PeriodStokes.Area
public import PeriodCycles.Forms

@[expose] public section

/-!
# Controlling an integral by its coefficients

A common compact target and a fixed complexity
bound suffice for a uniform estimate.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Stokes

open SharpLN.LN Set MeasureTheory Cycles Volumes Filter
open scoped Topology

variable {n m d : ℕ} {S : Set (RealSpace n)} {K : Set (RealSpace m)}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def estimate (n m d : ℕ) (K : Set (RealSpace m)) :=
  ‖(Cycles.multiplicity n)⁻¹‖ * ∑ I : Fin n → Fin m, minorBound n m d K I

theorem estimate_nonneg (n m d : ℕ) (K : Set (RealSpace m)) : 0 ≤ estimate n m d K := by
  unfold estimate minorBound
  positivity

theorem coefficient_bound {g : RealSpace n → RealSpace m} {ω : RealSpace m → Form n m E}
    (hg : Signs (mapGraph S g) d) (hs : IsCompact S) (hc : ContinuousOn g S)
    (hk : IsCompact K) (hm : MapsTo g S K) {b : ℝ} (hb : 0 ≤ b)
    (hω : ∀ x ∈ S, ∀ I : Fin n → Fin m, ‖ω (g x) (frame m ∘ I)‖ ≤ b) :
    ‖∫ x in S, density g ω x‖ ≤ estimate n m d K * b := by
  let u := ‖(Cycles.multiplicity n)⁻¹‖
  let B (I : Fin n → Fin m) := fun x => |minor I (fderiv ℝ g x)| * b
  have hi (I) : IntegrableOn (B I) S := (minor_integrable I hg hs hc).abs.mul_const b
  have hh := (integrable_finsetSum Finset.univ (fun i _ => hi i)).const_mul u
  have he : ∀ x ∈ S, ‖density g ω x‖ ≤ u * ∑ I, B I x := by
    intro x hx
    rw [density_eq,norm_smul]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum (fun I _ => ?_))) (norm_nonneg _)
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hω x hx I) (abs_nonneg _)
  have hp := norm_integral_le_of_norm_le hh ((ae_restrict_mem hs.isClosed.measurableSet).mono he)
  rw [integral_const_mul,integral_finsetSum _ (fun i _ => hi i)] at hp
  refine hp.trans ?_
  rw [estimate,mul_assoc,Finset.sum_mul]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun I _ => ?_)) (norm_nonneg _)
  simp only [B,integral_mul_const]
  exact mul_le_mul_of_nonneg_right (minor_bound I hg hs hc hk hm) hb


end SharpPeriods.Stokes
