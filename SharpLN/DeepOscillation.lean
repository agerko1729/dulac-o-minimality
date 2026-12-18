module

public import SharpLN.DeepLog
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Integrating the error of a log slope

On a radial half-strip the distance to the nearer boundary
increases with unit speed. Integration of an inverse-square
error costs only the reciprocal initial depth. Along a
circle an angular interval of length at most eight suffices.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN.DeepLog

noncomputable section

open Complex Metric Set

variable {P : ℂ → ℂ} {x v w : ℂ} {a b B : ℝ}

theorem log_norm_deriv {t : ℝ} (hP : HasDerivAt P w (t : ℂ)) (hn : P t ≠ 0) :
    HasDerivAt (fun t : ℝ => Real.log ‖P t‖) (w / P t).re t := by
  rcases mem_slitPlane_or_neg_mem_slitPlane hn with h | h
  · simpa only [Complex.log_re] using (hP.clog h).real_of_complex
  · simpa only [Complex.log_re, Pi.neg_apply, norm_neg, neg_div_neg_eq] using
      (hP.neg.clog h).real_of_complex

def defect (P : ℂ → ℂ) (m : ℤ) (z : ℂ) := Real.log ‖P z‖ - (m : ℝ) * z.re

def line (x v : ℂ) (t : ℝ) := x + v * (t : ℂ)

theorem line_deriv (m : ℤ) {t : ℝ} (hd : DifferentiableAt ℂ P (line x v t))
    (hn : P (line x v t) ≠ 0) :
    HasDerivAt (defect P m ∘ line x v) ((logRate P (line x v t) - m) * v).re t := by
  have hl := ((hasDerivAt_const_mul v (x := (t : ℂ))).const_add x)
  have hp := log_norm_deriv (hd.hasDerivAt.comp (t : ℂ) hl) hn
  have hr := hl.real_of_complex.const_mul (m : ℝ)
  have he : ((logRate P (line x v t) - m) * v).re =
      (deriv P (line x v t) * v / P (line x v t)).re - (m : ℝ) * v.re := by
    rw [logRate, sub_mul, div_mul_eq_mul_div, sub_re]
    simp
  rw [he]
  exact hp.sub hr

/-- A derivative majorized by the derivative of an explicit
function integrates to the endpoint difference. -/
private theorem comparison {f g f' g' : ℝ → ℝ} (hab : a ≤ b)
    (hf : ∀ t ∈ Icc a b, HasDerivAt f (f' t) t) (hg : ∀ t ∈ Icc a b, HasDerivAt g (g' t) t)
    (h : ∀ t ∈ Icc a b, |f' t| ≤ g' t) : |f b - f a| ≤ g b - g a := by
  have hm {F F' : ℝ → ℝ} (hd : ∀ t ∈ Icc a b, HasDerivAt F (F' t) t)
      (hu : ∀ t ∈ Icc a b, 0 ≤ F' t) : F a ≤ F b := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) (f' := F') ?_ ?_ ?_
      (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
    · exact fun t ht => (hd t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hd t (interior_subset ht)).hasDerivWithinAt
    · exact fun t ht => hu t (interior_subset ht)
  have hp := hm (fun t ht => (hg t ht).add (hf t ht))
    (fun t ht => by linarith [(abs_le.mp (h t ht)).1])
  have hn := hm (fun t ht => (hg t ht).sub (hf t ht))
    (fun t ht => sub_nonneg.mpr (abs_le.mp (h t ht)).2)
  simp only [Pi.add_apply, Pi.sub_apply] at hp hn
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem radial (m : ℤ) (ha : 0 < a) (hab : a ≤ b) (hv : ‖v‖ = 1)
    (hd : ∀ t ∈ Icc a b, DifferentiableAt ℂ P (line x v t))
    (hn : ∀ t ∈ Icc a b, P (line x v t) ≠ 0)
    (he : ∀ t ∈ Icc a b, ‖logRate P (line x v t) - m‖ ≤ B / t ^ 2) :
    |defect P m (line x v b) - defect P m (line x v a)| ≤ B / a - B / b := by
  have hg (t : ℝ) (ht : t ∈ Icc a b) : HasDerivAt (fun t => -B / t) (B / t ^ 2) t := by
    have hh := (hasDerivAt_const t (-B)).div (hasDerivAt_id' t) (ha.trans_le ht.1).ne'
    simp only [zero_mul, mul_one, zero_sub, neg_neg] at hh
    exact hh
  have ht := comparison hab (fun t ht => line_deriv m (hd t ht) (hn t ht)) hg (by
    intro t ht
    exact (abs_re_le_norm _).trans (by simpa [norm_mul, hv] using he t ht))
  simpa [neg_div, sub_eq_add_neg, add_comm] using ht

theorem angular (m : ℤ) (hab : a ≤ b) (hs : b - a ≤ 8)
    (hd : ∀ t ∈ Icc a b, DifferentiableAt ℂ P (line x I t))
    (hn : ∀ t ∈ Icc a b, P (line x I t) ≠ 0)
    (he : ∀ t ∈ Icc a b, ‖logRate P (line x I t) - m‖ ≤ B) :
    |defect P m (line x I b) - defect P m (line x I a)| ≤ 8 * B := by
  have ht := comparison hab (fun t ht => line_deriv m (hd t ht) (hn t ht))
    (fun t _ => hasDerivAt_const_mul B (x := t)) (by
      intro t h
      exact (abs_re_le_norm _).trans (by simpa [norm_mul] using he t h))
  have hn' := (norm_nonneg _).trans (he a (left_mem_Icc.mpr hab))
  exact ht.trans (by linarith [mul_le_mul_of_nonneg_left hs hn'])

end

end SharpLN.DeepLog
