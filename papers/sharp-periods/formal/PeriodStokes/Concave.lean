module

public import PeriodStokes.Body

@[expose] public section

/-!
# The maximizing point is Lipschitz

The penalty leaves a strictly concave quadratic
term in the intermediate point. Comparing the
midpoints of two choices gives a uniform bound.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Stokes

open Set Filter
open scoped Topology InnerProductSpace

namespace Body

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (B : Body E) (t : ℝ) (x y z w : E)

def mid (z w : E) := (1/2 : ℝ) • z + (1/2 : ℝ) • w

theorem mid_mem {z w : E} (hz : z ∈ B.S) (hw : w ∈ B.S) : mid z w ∈ B.S :=
  B.convex hz hw (by norm_num) (by norm_num) (by norm_num)

theorem mid_sq : ‖mid z w - x‖^2 = (‖z-x‖^2+‖w-x‖^2)/2-‖z-w‖^2/4 := by
  simp only [mid,← real_inner_self_eq_norm_sq,inner_add_left,inner_add_right,inner_sub_left,
    inner_sub_right,real_inner_smul_right,real_inner_comm]
  ring

theorem concave : B.score t x z + B.score t x w + (t/2)*‖z-w‖^2 ≤ 2*B.score t x (mid z w) := by
  obtain ⟨v,hv⟩ := B.score_eq t x (mid z w)
  have h₁ := B.score_le t x z v
  have h₂ := B.score_le t x w v
  rw [hv,candidate,penalty,mid_sq,mid_sq]
  unfold candidate penalty at h₁ h₂
  linarith

theorem gap (hw : w ∈ B.S) :
    (t/2)*‖B.point t x-w‖^2 ≤ B.score t x (B.point t x) - B.score t x w := by
  have h₁ := B.concave t x (B.point t x) w
  have h₂ := B.score_max t x _ (B.mid_mem (B.point_mem t x) hw)
  unfold value at h₂
  linarith

theorem switch :
    B.score t x z - B.score t x w + (B.score t y w - B.score t y z) = 4*t*⟪z-w,x-y⟫_ℝ := by
  simp only [score,norm_sub_sq_real,inner_sub_left,inner_sub_right]
  ring

theorem point_dist (ht : 0 < t) : ‖B.point t x-B.point t y‖ ≤ 4*‖x-y‖ := by
  let z := B.point t x
  let w := B.point t y
  have h₁ := B.gap t x w (B.point_mem t y)
  have h₂ := B.gap t y z (B.point_mem t x)
  change (t/2)*‖z-w‖^2 ≤ _ at h₁
  change (t/2)*‖w-z‖^2 ≤ _ at h₂
  rw [norm_sub_rev w z] at h₂
  have h' : (t/2)*‖z-w‖^2 + (t/2)*‖z-w‖^2 ≤
      B.score t x z - B.score t x w + (B.score t y w - B.score t y z) := add_le_add h₁ h₂
  rw [switch] at h'
  have h₃ : ‖z-w‖^2 ≤ 4*⟪z-w,x-y⟫_ℝ := by
    apply le_of_mul_le_mul_left _ ht
    linarith
  have h₄ := real_inner_le_norm (z-w) (x-y)
  change ‖z-w‖ ≤ _
  by_cases hz : ‖z-w‖ = 0
  · rw [hz]; positivity
  · apply le_of_mul_le_mul_left _ (lt_of_le_of_ne' (norm_nonneg _) hz)
    nlinarith only [h₃,h₄]

theorem point_lipschitz (ht : 0 < t) : LipschitzWith 4 (B.point t) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simpa only [NNReal.coe_ofNat,dist_eq_norm] using B.point_dist t x y ht

end Body


end SharpPeriods.Stokes
