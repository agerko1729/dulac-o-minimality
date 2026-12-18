module

public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Integral slopes deep inside a log annulus

A Cauchy estimate and periodicity give inverse-square decay in
the distance to the strip boundaries. This is integrable even
for a puncture. The argument uses a primitive only on discs.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN.DeepLog

noncomputable section

open Complex Metric Set

variable {P q g : ℂ → ℂ} {z a : ℂ} {M R : ℝ}

def period : ℂ := 2 * Real.pi * I

theorem period_norm : ‖period‖ = 2 * Real.pi := by simp [period, abs_of_pos Real.pi_pos]

theorem period_pos : 0 < ‖period‖ := by rw [period_norm]; positivity

theorem period_lt : ‖period‖ < 8 := by rw [period_norm]; linarith [Real.pi_lt_four]

/-- Estimate across one whole period by the oscillation of
the derivative, without selecting arguments. -/
theorem estimate_period (hd : ∀ x ∈ closedBall z 8, HasDerivAt g (q x) x)
    (hb : ∀ x ∈ closedBall z 8, ‖q x - q z‖ ≤ M)
    (he : g (z + period) = g z + a * period) : ‖q z - a‖ ≤ M := by
  have hs : z + period ∈ closedBall z 8 := by
    simpa [mem_closedBall, dist_eq_norm] using period_lt.le
  have hz := mem_closedBall_self (x := z) (show (0 : ℝ) ≤ 8 by norm_num)
  have hh := (convex_closedBall z 8).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x hx => ((hd x hx).sub (hasDerivAt_const_mul (q z))).hasDerivWithinAt) hb hz hs
  change ‖g (z + period) - q z * (z + period) - (g z - q z * z)‖ ≤ M * ‖z + period - z‖ at hh
  have h : g (z + period) - q z * (z + period) - (g z - q z * z) = (a - q z) * period := by
    rw [he]; ring
  rw [h, norm_mul, norm_sub_rev a, add_sub_cancel_left] at hh
  exact le_of_mul_le_mul_right hh period_pos

theorem cauchy_half (hr : 0 < R) (hq : DifferentiableOn ℂ q (ball z R))
    (hb : ∀ x ∈ ball z R, ‖q x‖ ≤ M) :
    ∀ y ∈ ball z (R / 2), ‖deriv q y‖ ≤ M / (R / 2) := by
  intro y hy
  have hs : closedBall y (R / 2) ⊆ ball z R := by
    intro x hx
    apply mem_ball.mpr
    linarith [mem_closedBall.mp hx, dist_triangle x y z, mem_ball.mp hy]
  have hf : DiffContOnCl ℂ q (ball y (R / 2)) :=
    ⟨hq.mono (ball_subset_closedBall.trans hs), hq.continuousOn.mono (closure_ball_subset_closedBall.trans hs)⟩
  exact norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity) hf
    (fun _ hx => hb _ (hs (sphere_subset_closedBall hx)))

private theorem osc {S : Set ℂ} (ho : IsOpen S) (hs : closedBall z 8 ⊆ S)
    (hq : DifferentiableOn ℂ q S) (hb : ∀ y ∈ closedBall z 8, ‖deriv q y‖ ≤ M) :
    ∀ x ∈ closedBall z 8, ‖q x - q z‖ ≤ 8 * M := by
  have hz : z ∈ closedBall z 8 := mem_closedBall_self (by norm_num)
  intro x hx
  have ht := (convex_closedBall z 8).norm_image_sub_le_of_norm_deriv_le
    (fun y hy => hq.differentiableAt (ho.mem_nhds (hs hy))) hb hz hx
  rw [← dist_eq_norm x z] at ht
  exact (ht.trans (mul_le_mul_of_nonneg_left (mem_closedBall.mp hx)
    ((norm_nonneg _).trans (hb _ hz)))).trans_eq (mul_comm _ _)

/-- Periodicity cancels the linear term of the Taylor estimate. -/
theorem inverse_square (hr : 64 < R) (hq : DifferentiableOn ℂ q (ball z R))
    (hb : ∀ x ∈ ball z R, ‖q x‖ ≤ M) (hp : ∀ x ∈ closedBall z 8, q (x + period) = q x) :
    ∀ x ∈ closedBall z 8, ‖q x - q z‖ ≤ 512 * M / R ^ 2 := by
  have hr' : 0 < R := by linarith
  have hd := hq.deriv isOpen_ball
  have hb' := cauchy_half hr' hq hb
  have hb'' := cauchy_half (half_pos hr') (hd.mono (ball_subset_ball (half_le_self hr'.le))) hb'
  have he (x : ℂ) (hx : x ∈ closedBall z 8) : ‖deriv q x‖ ≤ 64 * M / R ^ 2 := by
    have hs' : closedBall x 8 ⊆ ball z (R / 2 / 2) := by
      intro y hy
      apply mem_ball.mpr
      linarith [dist_triangle y x z, mem_closedBall.mp hx, mem_closedBall.mp hy]
    have hs : closedBall x 8 ⊆ ball z R := hs'.trans (ball_subset_ball (by linarith))
    have hosc := osc isOpen_ball hs hd (fun y hy => hb'' _ (hs' hy))
    have hz := estimate_period
      (fun y hy => (hq.differentiableAt (isOpen_ball.mem_nhds (hs hy))).hasDerivAt)
      hosc (show q (x + period) = q x + 0 * period by simp [hp x hx])
    rw [sub_zero] at hz
    refine hz.trans_eq ?_
    ring
  intro x hx
  exact (osc isOpen_ball (closedBall_subset_ball (by linarith)) hq he x hx).trans_eq (by ring)

def logRate (P : ℂ → ℂ) := fun z => deriv P z / P z

theorem rate_periodic (hp : Function.Periodic P period) : Function.Periodic (logRate P) period := by
  intro z
  have hd : deriv P (z + period) = deriv P z := by
    rw [← deriv_comp_add_const]
    exact congrArg (fun f => deriv f z) (funext hp)
  rw [logRate, hd, hp, logRate]

/-- An integral exponent of bounded absolute value approximates
the logarithmic derivative, with inverse-square error. -/
theorem slope (hr : 64 < R) (hP : DifferentiableOn ℂ P (ball z R))
    (hn : ∀ x ∈ ball z R, P x ≠ 0) (hp : Function.Periodic P period)
    (hb : ∀ x ∈ ball z R, ‖logRate P x‖ ≤ M) :
    ∃ m : ℤ, |(m : ℝ)| ≤ M ∧ ‖logRate P z - m‖ ≤ 512 * M / R ^ 2 := by
  let q := logRate P
  have hq : DifferentiableOn ℂ q (ball z R) := (hP.deriv isOpen_ball).div hP hn
  obtain ⟨g, hg⟩ := hq.isExactOn_ball
  let F := fun x => P x / Complex.exp (g x)
  have hconst (x) (hx : x ∈ ball z R) : HasDerivAt F 0 x := by
    have hd := (hP.differentiableAt (isOpen_ball.mem_nhds hx)).hasDerivAt
    have ht := hd.div (hg x hx).cexp (Complex.exp_ne_zero _)
    have he : deriv P x * Complex.exp (g x) - P x * (Complex.exp (g x) * q x) = 0 := by
      unfold q logRate
      field_simp [hn x hx]
      ring
    rw [he, zero_div] at ht
    exact ht
  have hz : z ∈ ball z R := mem_ball_self (by linarith)
  have hy : z + period ∈ ball z R := by simpa [mem_ball, dist_eq_norm] using period_lt.trans (show 8 < R by linarith)
  have ht := (convex_ball z R).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := fun _ => 0) (C := 0) (fun x hx => (hconst x hx).hasDerivWithinAt)
    (fun _ _ => norm_zero.le) hz hy
  have he : F (z + period) = F z := by simpa [sub_eq_zero] using ht
  unfold F at he
  rw [hp, div_eq_div_iff (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)] at he
  obtain ⟨m, hm⟩ := exp_eq_exp_iff_exists_int.mp (mul_left_cancel₀ (hn z hz) he.symm)
  change g (z + period) = g z + (m : ℂ) * period at hm
  refine ⟨m, ?_, ?_⟩
  · have h := (convex_ball z R).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x hx => (hg x hx).hasDerivWithinAt) hb hz hy
    rw [hm, add_sub_cancel_left, add_sub_cancel_left, norm_mul] at h
    simpa using le_of_mul_le_mul_right h period_pos
  · exact estimate_period (fun x hx => hg x (closedBall_subset_ball (by linarith) hx))
      (inverse_square hr hq hb (fun x _ => rate_periodic hp x)) hm

private theorem far {m n : ℤ} (hm : m ≠ n) {x : ℂ} (hx : ‖x - (n : ℂ)‖ < 1 / 2) :
    1 / 2 < ‖x - (m : ℂ)‖ := by
  have hz : (1 : ℤ) ≤ |n - m| := by
    have := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hm))
    omega
  have ht : (1 : ℝ) ≤ ‖(n : ℂ) - m‖ := by
    rw [← Int.cast_sub]
    simpa [-Int.cast_sub] using (Int.cast_le (R := ℝ)).mpr hz
  have hs := dist_triangle (n : ℂ) x (m : ℂ)
  rw [dist_comm (n : ℂ) x] at hs
  simp only [dist_eq_norm] at hs
  linarith

/-- Uniformity of the slope on any connected parameter family,
which may include positions and frozen coordinates. -/
theorem common_slope {α : Type*} [TopologicalSpace α] {V : Set α} (hc : IsConnected V)
    {f : α → ℂ} (hf : ContinuousOn f V) {ε : α → ℝ}
    (hs : ∀ x ∈ V, ε x < 1 / 2)
    (hb : ∀ x ∈ V, ∃ m : ℤ, |(m : ℝ)| ≤ M ∧ ‖f x - m‖ ≤ ε x) :
    ∃ m : ℤ, |(m : ℝ)| ≤ M ∧ ∀ x ∈ V, ‖f x - m‖ ≤ ε x := by
  obtain ⟨y, hy⟩ := hc.nonempty
  obtain ⟨m, hm, he⟩ := hb y hy
  refine ⟨m, hm, ?_⟩
  have ht (x : α) (hx : x ∈ V) : ‖f x - (m : ℂ)‖ ≠ 1 / 2 := by
    obtain ⟨n, _, hn⟩ := hb x hx
    by_cases hmn : m = n
    · subst n; exact (hn.trans_lt (hs x hx)).ne
    · exact (far hmn (hn.trans_lt (hs x hx))).ne'
  intro x hx
  have hd := hc.isPreconnected.gt_of_ne (hf.sub continuousOn_const).norm ht
    ⟨y, hy, he.trans_lt (hs y hy)⟩ hx
  obtain ⟨n, _, hn⟩ := hb x hx
  have hmn : m = n := by
    by_contra h
    exact (far h (hn.trans_lt (hs x hx))).not_gt hd
  rwa [hmn]

end

end SharpLN.DeepLog
