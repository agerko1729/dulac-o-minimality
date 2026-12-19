module

public import PeriodRoots.Flat

@[expose] public section

/-!
# The root equations in coordinates
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Roots

open scoped BigOperators

open SharpLN.LN SharpPeriods.Exponential Finset Matrix SharpPeriods.Horizontal

variable {r : ℕ} (z v w : Space r) (k : Fin r)

def term (i j : Fin r) := fraction z v i j * (w i - w j)

theorem motion_act : (motion z v *ᵥ w) k = 2 * ∑ j, term z v w k j := by
  let f := fun i j => mark i k * term z v w i j
  have he (i j : Fin r) : fraction z v i j * (diff i j k * (w i - w j)) = f i j + f j i := by
    unfold f term diff
    rw [flip z v i j]
    ring
  simp only [motion,Matrix.sum_mulVec,Matrix.smul_mulVec,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    edge_action,he,symmetric_sum]
  have ha : (∑ i, ∑ j, f i j) = ∑ j, term z v w k j := by
    unfold f mark
    rw [Finset.sum_comm]
    simp
  rw [ha,two_mul]

theorem apply_eq (z v : Space (r+1)) :
    (differential z v *ᵥ w) k =
      (1/2 : ℂ) * (∑ j, term (Fin.init z) (Fin.init v) w k j) + scalar z v * w k := by
  rw [action_eq,Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,
    Pi.add_apply,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,motion_act]
  ring

theorem horizontal {k : ℕ} {U : Set (RealSpace k)} (φ : RealSpace k → Space (r+1))
    (Y : RealSpace k → Space r)
    (ho : IsOpen U) (hφ : Set.MapsTo φ U (forms r).base)
    (hf : ∀ x ∈ U, DifferentiableAt ℝ φ x)
    (hd : ∀ x ∈ U, ∀ i, DifferentiableAt ℝ (fun y => Y y i) x)
    (he : ∀ x ∈ U, ∀ t i, realVector Y x t i =
      (1/2 : ℂ) * (∑ j, term (Fin.init (φ x)) (Fin.init (fderiv ℝ φ x t)) (Y x) i j) +
        scalar (φ x) (fderiv ℝ φ x t) * Y x i) :
    (system r).RealSolution U φ Y :=
  ⟨ho,hφ,hf,hd,fun x hx t => funext fun i => (he x hx t i).trans (apply_eq ..).symm⟩

end SharpPeriods.Roots
