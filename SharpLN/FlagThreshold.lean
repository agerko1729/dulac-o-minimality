module

public import SharpLN.FlagPalettes
public import SharpLN.FlagRecursion
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# A perturbation threshold through the complete dimension descent

Using the clearances of `FlagDirections.palettes`, charge the product of
their denominators at every codimension in every dimension up to the
starting dimension. A recursion path can visit each positive dimension
at most once, so this product suffices for all paths at once.
-/

namespace SharpLN.FlagRecursion

open FlagDirections

set_option autoImplicit false

/-- Cumulative denominator after the first `j` faces in dimension `k`. -/
def loss (k j : ℕ) : ℕ :=
  Nat.rec 1 (fun i n => n * denominator k (width k i)) j

/-- Product of the maximum losses in dimensions `1` through `k`. -/
def total (k : ℕ) : ℕ :=
  Nat.rec 1 (fun i n => n * loss (i+1) (i+1)) k

/-- A bound for the inverse threshold if `1/B ≤ b` and `k ≤ q`. -/
def inverseThreshold (q B : ℕ) : ℕ := 2 * B * total q

theorem loss_primrec : Primrec₂ loss :=
  Primrec.nat_rec (.const _) (Primrec.nat_mul.comp₂ (Primrec.snd.comp₂ .right)
    (bounds_primrec.2.comp₂ .left (Primrec.fst.comp₂ .right)))

theorem total_primrec : Primrec total :=
  Primrec.nat_rec₁ _ (Primrec.nat_mul.comp₂ .right
    ((loss_primrec.comp Primrec.succ Primrec.succ).comp₂ .left))

theorem inverseThreshold_primrec : Primrec₂ inverseThreshold :=
  (Primrec.nat_mul.comp (Primrec.nat_mul.comp (.const _) .snd)
    (total_primrec.comp .fst)).to₂

theorem denominator_pos (k h : ℕ) : 0 < denominator k h := by
  unfold denominator
  positivity

theorem loss_mono (k : ℕ) : Monotone (loss k) := by
  apply monotone_nat_of_le_succ
  intro j
  exact Nat.le_mul_of_pos_right _ (denominator_pos _ _)

theorem loss_pos (k j : ℕ) : 0 < loss k j :=
  lt_of_lt_of_le Nat.zero_lt_one (loss_mono k (Nat.zero_le j))

theorem total_mono : Monotone total := by
  apply monotone_nat_of_le_succ
  intro i
  exact Nat.le_mul_of_pos_right _ (loss_pos _ _)

theorem total_pos (k : ℕ) : 0 < total k :=
  lt_of_lt_of_le Nat.zero_lt_one (total_mono (Nat.zero_le k))

theorem total_covers {j k : ℕ} (hj : 0 < j) (hjk : j ≤ k) :
    total (k-j) * loss k j ≤ total k := by
  cases k with
  | zero => omega
  | succ i =>
    exact Nat.mul_le_mul (total_mono (show i+1-j ≤ i by omega)) (loss_mono (i+1) hjk)

noncomputable section

/-- Updated angle after `j` faces. -/
def angle (k j : ℕ) (b : ℝ) : ℝ := b / loss k j

/-- Sufficient threshold, allowed to be smaller than the recursive minimum. -/
def threshold (k : ℕ) (b : ℝ) : ℝ := b / (2 * total k)

theorem angle_zero (k : ℕ) (b : ℝ) : angle k 0 b = b := by simp [angle, loss]

theorem angle_succ (k j : ℕ) (b : ℝ) :
    angle k (j+1) b = angle k j b * (radius k (width k j) / 2) := by
  rw [clearance, mul_one_div]
  unfold angle
  rw [div_div, ← Nat.cast_mul]
  rfl

theorem angle_pos (k j : ℕ) {b : ℝ} (hb : 0 < b) : 0 < angle k j b :=
  div_pos hb (Nat.cast_pos.mpr (loss_pos _ _))

theorem angle_le (k j : ℕ) {b : ℝ} (hb : 0 ≤ b) : angle k j b ≤ b := by
  apply div_le_self hb
  exact_mod_cast (show 1 ≤ loss k j from loss_pos _ _)

theorem threshold_pos (k : ℕ) {b : ℝ} (hb : 0 < b) : 0 < threshold k b :=
  div_pos hb (mul_pos (by norm_num) (Nat.cast_pos.mpr (total_pos k)))

theorem threshold_le_half (k : ℕ) {b : ℝ} (hb : 0 ≤ b) : threshold k b ≤ b/2 := by
  apply div_le_div_of_nonneg_left hb (by norm_num)
  have h : (1 : ℝ) ≤ total k := by exact_mod_cast (show 1 ≤ total k from total_pos k)
  exact le_mul_of_one_le_right (by norm_num) h

/-- It is safe to keep the same perturbation at every child. -/
theorem threshold_le_child {k j : ℕ} (hj : 0 < j) (hjk : j ≤ k) {b : ℝ} (hb : 0 ≤ b) :
    threshold k b ≤ threshold (k-j) (angle k j b) := by
  unfold threshold angle
  rw [div_div, mul_left_comm (loss k j : ℝ), mul_comm (loss k j : ℝ), ← Nat.cast_mul]
  have hc := total_covers hj hjk
  have hp := Nat.mul_pos (total_pos (k-j)) (loss_pos k j)
  exact div_le_div_of_nonneg_left hb (mul_pos (by norm_num) (Nat.cast_pos.mpr hp))
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hc) (by norm_num))

theorem threshold_lower {k q B : ℕ} (hk : k ≤ q) (hB : 0 < B)
    {b : ℝ} (hb : 1 / (B : ℝ) ≤ b) :
    1 / (inverseThreshold q B : ℝ) ≤ threshold k b := by
  have hb' : 0 ≤ (1 : ℝ) / B := by positivity
  have hden : 0 < (2 : ℝ) * total k :=
    mul_pos (by norm_num) (Nat.cast_pos.mpr (total_pos k))
  calc
    _ = (1 / (B : ℝ)) / (2 * total q) := by
      simp only [inverseThreshold, Nat.cast_mul, Nat.cast_ofNat, div_div]
      congr 1
      ring
    _ ≤ (1 / (B : ℝ)) / (2 * total k) :=
      div_le_div_of_nonneg_left hb' hden
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (total_mono hk)) (by norm_num))
    _ ≤ _ := div_le_div_of_nonneg_right hb hden.le

/-- Numerical part of the induction in Lemma 2.1. The input is an arbitrary
sample-counting relation. The geometric reduction, including the score
bound on the partitions, is an explicit hypothesis. Each child can have
different complexity and a worse angle. -/
theorem angular_count_le (R : ℕ → ℝ → ℝ → ℕ → ℕ → Prop)
    (score : ℕ → ℕ → ℕ) (m q : ℕ)
    (base : ∀ b η D N, 0 < b → b ≤ 1 → η ≤ 1 → R 0 b η D N → N ≤ (D+2)^(score m q))
    (reduce : ∀ k b η D N, 0 < k → k ≤ q → 0 < b → b ≤ 1 → η ≤ threshold k b → R k b η D N →
      ∃ P ≤ (D+2)^(score m q), ∀ V : ℕ,
        (∀ j, 0 < j → j ≤ k → ∀ D' ≤ P, ∀ N', R (k-j) (angle k j b) η D' N' → N' ≤ V) →
        N ≤ P * (∑ j ∈ Finset.range k, P^(2*(j+1)) * V))
    {k D N : ℕ} {b η : ℝ} (hk : k ≤ q) (hb : 0 < b) (hb1 : b ≤ 1) (he : η ≤ threshold k b)
    (hN : R k b η D N) : N ≤ (D+2)^(uniformExponent score m q) := by
  let C (k D N : ℕ) := ∃ b η, 0 < b ∧ b ≤ 1 ∧ η ≤ threshold k b ∧ R k b η D N
  refine count_le C score m q ?_ ?_ hk ⟨b, η, hb, hb1, he, hN⟩
  · rintro D N ⟨b, η, hb, hb1, he, hN⟩
    have he1 := he.trans (threshold_le_half _ hb.le)
    exact base b η D N hb hb1 ((he1.trans (half_le_self hb.le)).trans hb1) hN
  · rintro k D N hk0 hk ⟨b, η, hb, hb1, he, hN⟩
    obtain ⟨P, hP, hs⟩ := reduce k b η D N hk0 hk hb hb1 he hN
    refine ⟨P, hP, fun V hV => hs V ?_⟩
    intro j hj hjk D' hD' N' hN'
    apply hV (k-j) (by omega) D' hD' N'
    exact ⟨angle k j b, η, angle_pos _ _ hb, (angle_le _ _ hb.le).trans hb1,
      he.trans (threshold_le_child hj hjk hb.le), hN'⟩

end

end SharpLN.FlagRecursion
