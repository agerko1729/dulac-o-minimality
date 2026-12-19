module

public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Logarithmic derivatives from one-variable valency

Apply the quantitative inverse function theorem at the maximum
of the boundary-distance-weighted logarithmic derivative. The
derivative estimate is obtained by Cauchy's inequality. Only
regular preimages in the closed unit disc have to be counted.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN.LogValency

noncomputable section

open Metric Set Complex

variable {q g P : ℂ → ℂ} {w a : ℂ} {r : ℝ}

/-- A primitive of the logarithmic derivative gives an
exponential representation up to a nonzero constant. -/
theorem primitive (hP : DifferentiableOn ℂ P (ball 0 2))
    (hn : ∀ z ∈ ball 0 2, P z ≠ 0) :
    ∃ g, (∀ z ∈ ball 0 2, HasDerivAt g (deriv P z / P z) z) ∧
      ∀ z ∈ ball 0 2, P z = P 0 * Complex.exp (g z) := by
  have hq := (hP.deriv isOpen_ball).div hP hn
  obtain ⟨g, h₀, hg⟩ := hq.isExactOn_ball.with_val_at 0 0
  refine ⟨g, hg, fun z hz => ?_⟩
  let F := fun z => P z / Complex.exp (g z)
  have he (z : ℂ) (hz : z ∈ ball 0 2) : HasDerivAt F 0 z := by
    have hd := (hP.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have ht := hd.div (hg z hz).cexp (Complex.exp_ne_zero _)
    have h : deriv P z * Complex.exp (g z) - P z * (Complex.exp (g z) * (deriv P z / P z)) = 0 := by
      field_simp [hn z hz]
      ring
    rw [Pi.div_apply, h, zero_div] at ht
    exact ht
  have hdiff := (convex_ball (0 : ℂ) 2).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := fun _ => 0) (C := 0) (fun x hx => (he x hx).hasDerivWithinAt)
    (fun _ _ => norm_zero.le) (mem_ball_self (show (0 : ℝ) < 2 by norm_num)) hz
  have ha : F z = F 0 := by simpa [sub_eq_zero] using hdiff
  simpa [F, h₀, div_eq_iff (Complex.exp_ne_zero _)] using ha

/-- Uniform half-relative error in the derivative gives an
explicit disc of values, and all lifts there are regular. -/
theorem disc_image (hr : 0 < r) (ha : a ≠ 0) (hd : ∀ z ∈ closedBall w r, HasDerivAt g (q z) z)
    (he : ∀ z ∈ closedBall w r, ‖q z - a‖ ≤ ‖a‖ / 2) :
    ∀ y ∈ closedBall (g w) (‖a‖ / 2 * r), ∃ z ∈ closedBall w r, g z = y ∧ q z ≠ 0 := by
  let L := a • ContinuousLinearMap.id ℂ ℂ
  let V : L.NonlinearRightInverse := {
    toFun := fun z => z / a
    nnnorm := ‖a‖₊⁻¹
    bound' := by intro y; simp [div_eq_mul_inv, mul_comm]
    right_inv' := by intro y; exact mul_div_cancel₀ _ ha
  }
  have hf : ApproximatesLinearOn g L (closedBall w r) (‖a‖₊ / 2) := by
    intro x hx y hy
    have hm := (convex_closedBall w r).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun z hz => ((hd z hz).sub (hasDerivAt_const_mul a)).hasDerivWithinAt) he hy hx
    change ‖g x - a * x - (g y - a * y)‖ ≤ _ at hm
    change ‖g x - g y - a * (x - y)‖ ≤ _
    rw [mul_sub, sub_sub_sub_comm]
    exact hm
  have hsur := hf.surjOn_closedBall_of_nonlinearRightInverse V hr.le Subset.rfl
  have hb : ((V.nnnorm : ℝ)⁻¹ - ((‖a‖₊ / 2 : NNReal) : ℝ)) = ‖a‖ / 2 := by
    simp [V]; ring
  rw [hb] at hsur
  intro y hy
  obtain ⟨z, hz, h⟩ := hsur hy
  refine ⟨z, hz, h, fun hzero => ?_⟩
  have hv := he z hz
  rw [hzero, zero_sub, norm_neg] at hv
  linarith [norm_pos_iff.mpr ha]

private theorem subset_two : closedBall (0 : ℂ) 1 ⊆ ball 0 2 :=
  closedBall_subset_ball (by norm_num)

private theorem small_subset (w : ℂ) {s : ℝ} (hs : s ≤ 1 - ‖w‖) :
    closedBall w s ⊆ closedBall 0 1 := by
  intro x hx
  rw [mem_closedBall, dist_zero_right]
  have h := dist_triangle x w 0
  simp only [dist_zero_right] at h
  linarith [mem_closedBall.mp hx]

theorem weighted_max (hq : DifferentiableOn ℂ q (ball 0 2)) (h₀ : q 0 ≠ 0) :
    ∃ w, let r := 1 - ‖w‖
      0 < r ∧ q w ≠ 0 ∧ ‖q 0‖ ≤ r * ‖q w‖ ∧
        ∀ z ∈ closedBall w (r / 2), ‖q z‖ ≤ 2 * ‖q w‖ := by
  let J := fun z : ℂ => (1 - ‖z‖) * ‖q z‖
  have hc : ContinuousOn J (closedBall 0 1) :=
    (continuous_const.sub continuous_norm).continuousOn.mul ((hq.continuousOn.mono subset_two).norm)
  have hmem : (0 : ℂ) ∈ closedBall 0 1 := mem_closedBall_self zero_le_one
  obtain ⟨w, hw, hm⟩ := (isCompact_closedBall _ _).exists_isMaxOn ⟨0, hmem⟩ hc
  let r := 1 - ‖w‖
  have hn : ‖q 0‖ ≤ r * ‖q w‖ := by simpa [J, r] using hm hmem
  have hp := (norm_pos_iff.mpr h₀).trans_le hn
  have hr : 0 < r := pos_of_mul_pos_left hp (norm_nonneg _)
  refine ⟨w, hr, norm_pos_iff.mp (pos_of_mul_pos_right hp hr.le), hn, ?_⟩
  intro z hz
  change z ∈ closedBall w (r / 2) at hz
  have hb := hm (small_subset w (show r / 2 ≤ r by linarith) hz)
  have hs : r / 2 ≤ 1 - ‖z‖ := by
    have ht := dist_triangle z w 0
    simp only [dist_zero_right] at ht
    have hv := mem_closedBall.mp hz
    unfold r at *
    linarith
  have h := (mul_le_mul_of_nonneg_right hs (norm_nonneg (q z))).trans hb
  apply le_of_mul_le_mul_left _ hr
  change r / 2 * ‖q z‖ ≤ r * ‖q w‖ at h
  linarith

/-- Cauchy's inequality on a concentric subdisc at each point
bounds the variation of the logarithmic derivative. -/
theorem variation (hq : DifferentiableOn ℂ q (ball 0 2)) (hr : 0 < r) (hw : r ≤ 1 - ‖w‖)
    (hb : ∀ z ∈ closedBall w (r / 2), ‖q z‖ ≤ 2 * ‖q w‖) :
    ∀ z ∈ closedBall w (r / 16), ‖q z - q w‖ ≤ ‖q w‖ / 2 := by
  have hs := (small_subset w (show r / 2 ≤ 1 - ‖w‖ by linarith)).trans subset_two
  have hp := (small_subset w (show r / 16 ≤ 1 - ‖w‖ by linarith)).trans subset_two
  have hd (x : ℂ) (hx : x ∈ closedBall w (r / 16)) : ‖deriv q x‖ ≤ 2 * ‖q w‖ / (r / 4) := by
    have ht : closedBall x (r / 4) ⊆ closedBall w (r / 2) := by
      intro y hy
      apply mem_closedBall.mpr
      linarith [dist_triangle y x w, mem_closedBall.mp hx, mem_closedBall.mp hy]
    have he : DiffContOnCl ℂ q (ball x (r / 4)) :=
      ⟨hq.mono (ball_subset_closedBall.trans (ht.trans hs)),
        hq.continuousOn.mono (closure_ball_subset_closedBall.trans (ht.trans hs))⟩
    exact norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity) he
      (fun _ hy => hb _ (ht (sphere_subset_closedBall hy)))
  intro z hz
  have ht := (convex_closedBall w (r / 16)).norm_image_sub_le_of_norm_deriv_le
    (fun x hx => hq.differentiableAt (isOpen_ball.mem_nhds (hp hx))) hd
    (mem_closedBall_self (by positivity)) hz
  have hdist : ‖z - w‖ ≤ r / 16 := by simpa [dist_eq_norm] using mem_closedBall.mp hz
  refine ht.trans ((mul_le_mul_of_nonneg_left hdist (by positivity)).trans_eq ?_)
  field_simp
  ring

/-- A bound on regular preimages alone. It need only hold for
finite subsets, uniformly in the value. -/
def Valency (P : ℂ → ℂ) (N : ℕ) : Prop :=
  ∀ (c : ℂ) (S : Finset ℂ),
    (∀ z ∈ S, ‖z‖ ≤ 1 ∧ P z = c ∧ deriv P z ≠ 0) → S.card ≤ N

private def period : ℂ := 2 * Real.pi * I

private theorem period_norm : ‖period‖ = 2 * Real.pi := by
  simp [period, abs_of_pos Real.pi_pos]

/-- The estimate is independent of the size of the output
and holds for arbitrarily small nonzero values. -/
theorem log_derivative {N : ℕ} (hP : DifferentiableOn ℂ P (ball 0 2))
    (hn : ∀ z ∈ ball 0 2, P z ≠ 0) (hv : Valency P N) :
    ‖deriv P 0 / P 0‖ ≤ 64 * Real.pi * (N + 1) := by
  classical
  let q := fun z => deriv P z / P z
  have hq : DifferentiableOn ℂ q (ball 0 2) := (hP.deriv isOpen_ball).div hP hn
  by_contra! h
  have hpos : 0 < ‖q 0‖ := (by positivity : 0 < 64 * Real.pi * (N + 1)).trans h
  obtain ⟨w, hr, hw, hmax, hb⟩ := weighted_max hq (norm_pos_iff.mp hpos)
  let r := 1 - ‖w‖
  have hz' : closedBall w (r / 16) ⊆ closedBall 0 1 := small_subset w (by unfold r; linarith)
  have hball := hz'.trans subset_two
  have hm : w ∈ ball 0 2 := hball (mem_closedBall_self (by unfold r; positivity))
  obtain ⟨g, hg, he⟩ := primitive hP hn
  have hl := disc_image (show 0 < r / 16 by unfold r; positivity) hw
    (fun z hz => hg z (hball hz)) (variation hq hr le_rfl hb)
  let y := fun j : Fin (N + 1) => g w + (j.val : ℂ) * period
  have hy (j : Fin (N + 1)) : y j ∈ closedBall (g w) (‖q w‖ / 2 * (r / 16)) := by
    have hj : (j.val : ℝ) ≤ N + 1 := by exact_mod_cast j.isLt.le
    have ht := mul_le_mul_of_nonneg_right hj (show 0 ≤ 2 * Real.pi by positivity)
    have hu : 64 * Real.pi * (N + 1) < r * ‖q w‖ := h.trans_le hmax
    rw [mem_closedBall, dist_eq_norm]
    simp only [y, add_sub_cancel_left, norm_mul, norm_natCast, period_norm]
    linarith
  choose z hz hgz hne using fun j => hl (y j) (hy j)
  have hi : Function.Injective z := by
    intro i j heq
    have ht : y i = y j := (hgz i).symm.trans ((congrArg g heq).trans (hgz j))
    have hp : period ≠ 0 := norm_pos_iff.mp (by rw [period_norm]; positivity)
    have hu : (i.val : ℂ) = j.val := mul_right_cancel₀ hp (add_left_cancel ht)
    exact Fin.ext (Nat.cast_injective hu)
  have ht := hv (P w) (Finset.univ.image z) (by
    intro x hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
    refine ⟨by simpa using hz' (hz j), ?_, ?_⟩
    · rw [he _ (hball (hz j)), he w hm, hgz j]
      simp [y, Complex.exp_add, period, Complex.exp_nat_mul_two_pi_mul_I]
    · intro hzero
      apply hne j
      simp [hzero])
  rw [Finset.card_image_of_injective _ hi, Finset.card_univ, Fintype.card_fin] at ht
  omega

end

end SharpLN.LogValency
