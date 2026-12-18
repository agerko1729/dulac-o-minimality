module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lateral walls of a band in §4.3

The argument uses finitely many equally spaced candidate radii. It
works in the augmented coordinates, so a wall for a reciprocal
coordinate is treated just like an outer wall.
-/

public section

set_option autoImplicit false

namespace SharpLN

/-- Avoid the closed intervals of radius `r` about `n` samples.
No bound on the sizes of the samples is needed. -/
theorem exists_clear_radius (a b r : ℝ) (hr : 0 ≤ r) (n : ℕ)
    (hwidth : 2 * n * r < b - a) (p : Fin n → ℝ) :
    ∃ t ∈ Set.Ioo a b, ∀ j, r < |t - p j| := by
  classical
  let δ := (b - a - 2 * n * r) / ((n : ℝ) + 2)
  have hd : 0 < δ := div_pos (sub_pos.mpr hwidth) (by positivity)
  have he : δ * ((n : ℝ) + 2) = b - a - 2 * n * r :=
    div_mul_cancel₀ _ (by positivity)
  let c (i : Fin (n+1)) := a + δ + (2*r + δ) * (i.val : ℝ)
  have hstep : 0 ≤ 2*r + δ := by linarith
  have hc (i : Fin (n+1)) : c i ∈ Set.Ioo a b := by
    have hi : (i.val : ℝ) ≤ n := Nat.cast_le.mpr (Nat.le_of_lt_succ i.isLt)
    have hpos : 0 ≤ (2*r + δ) * (i.val : ℝ) := mul_nonneg hstep (Nat.cast_nonneg _)
    have hmax := mul_le_mul_of_nonneg_left hi hstep
    dsimp [c]
    constructor
    · linarith
    · linarith
  have hdist {i j : Fin (n+1)} (hij : i < j) : 2*r < c j - c i := by
    have hlt : i.val + 1 ≤ j.val := hij
    have hcast : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast hlt
    have := mul_le_mul_of_nonneg_left hcast hstep
    dsimp [c]
    linarith
  by_contra! h
  choose f hf using fun i => h (c i) (hc i)
  have hne {i j : Fin (n+1)} (hij : i < j) : f i ≠ f j := by
    intro heq
    have hi := (abs_le.mp (hf i)).1
    have hj := (abs_le.mp (hf j)).2
    rw [heq] at hi
    linarith [hdist hij]
  have hi : Function.Injective f := by
    intro i j hij
    rcases lt_trichotomy i j with h | h | h
    · exact (hne h hij).elim
    · exact h
    · exact (hne h hij.symm).elim
  have hcard := Fintype.card_le_of_injective _ hi
  simp only [Fintype.card_fin] at hcard
  omega

/-- The total loss from excluding two sets of at most `q` samples at
distance `δ + L` is at most one quarter of the available width. -/
theorem cut_clearance (q b : ℝ) (hq : 0 ≤ q) (hb : 0 ≤ b) :
    4 * q * ((2 + 6 * Real.sqrt q) * b / (128 * (1+q)^2)) ≤ b / 4 := by
  have hs : Real.sqrt q ≤ 1 + q := by
    nlinarith [Real.sq_sqrt hq, sq_nonneg (Real.sqrt q - 1)]
  have hlin : 2 + 6 * Real.sqrt q ≤ 8 * (1+q) := by linarith
  have h1 := mul_le_mul_of_nonneg_left hlin hq
  have hprod : q * (2 + 6 * Real.sqrt q) ≤ 8 * (1+q)^2 := by nlinarith
  have h2 := mul_le_mul_of_nonneg_right hprod hb
  rw [← mul_div_assoc, div_le_iff₀ (by positivity : (0 : ℝ) < 128 * (1+q)^2)]
  linarith

/-- Choose walls simultaneously in all lateral coordinates. For a
point in the band which lies inside the proposed walls (even weakly),
every wall inequality is strict. The geometric input here is the
closeness to the samples inside the larger box. -/
theorem lateral_walls {X ι : Type*} (band : Set X) (ξ : X → ι → ℂ)
    (b q : ℝ) (hb : 0 < b) (hq : 0 ≤ q) (n : ℕ) (hn : (n : ℝ) ≤ 2*q)
    (sample : Fin n → ι → ℂ)
    (hcover : ∀ x ∈ band, (∀ i, ‖ξ x i‖ ≤ 1 + 4*b) →
      ∃ j, ∀ i, ‖ξ x i - sample j i‖ ≤ (2 + 6 * Real.sqrt q)*b / (128*(1+q)^2)) :
    ∃ R : ι → ℝ, (∀ i, R i ∈ Set.Ioo (1 + 2*b) (1 + 3*b)) ∧
      ∀ x ∈ band, (∀ i, ‖ξ x i‖ ≤ R i) → ∀ i, ‖ξ x i‖ < R i := by
  let r := (2 + 6 * Real.sqrt q)*b / (128*(1+q)^2)
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hsmall : 4 * q * r ≤ b/4 := cut_clearance q b hq hb.le
  have hw : 2 * n * r < (1 + 3*b) - (1 + 2*b) := by
    have := mul_le_mul_of_nonneg_right hn hr
    linarith
  choose R hR hfar using
    fun i => exists_clear_radius _ _ r hr n hw (fun j => ‖sample j i‖)
  refine ⟨R, hR, ?_⟩
  intro x hx hbox i
  have hlarger (l : ι) : ‖ξ x l‖ ≤ 1 + 4*b :=
    (hbox l).trans (by linarith [(hR l).2])
  obtain ⟨j, hj⟩ := hcover x hx hlarger
  refine lt_of_le_of_ne (hbox i) ?_
  intro heq
  have hnear := (abs_norm_sub_norm_le (ξ x i) (sample j i)).trans (hj i)
  rw [heq] at hnear
  exact (not_lt_of_ge hnear) (hfar i j)

end SharpLN
