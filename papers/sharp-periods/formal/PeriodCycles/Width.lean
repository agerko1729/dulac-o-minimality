module

public import PeriodCycles.Affine
public import PeriodCycles.Refine

@[expose] public section

/-!
# Diameter estimates for barycentric subdivision

Affine simplex coordinates oscillate by at most their
original width times n/(n+1) about the barycenter.
The same estimate propagates along a coning step.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Cycles

open CategoryTheory Set Transport Convexity

namespace Chains

variable {p n k : ℕ} {D : ℝ}

def ratio (n : ℕ) : ℝ := n / ((n : ℝ)+1)

theorem ratio_nonneg (n : ℕ) : 0 ≤ ratio n := by unfold ratio; positivity

theorem ratio_lt_one (n : ℕ) : ratio n < 1 := by
  apply (div_lt_one (by positivity : 0 < (n:ℝ)+1)).mpr
  linarith

theorem ratio_mono : Monotone ratio := by
  intro n k h
  apply (div_le_div_iff₀ (by positivity : 0 < (n:ℝ)+1) (by positivity : 0 < (k:ℝ)+1)).mpr
  have hh : (n:ℝ) ≤ k := Nat.cast_le.mpr h
  nlinarith

def fraction (n : ℕ) : unitInterval := ⟨ratio n,ratio_nonneg n,(ratio_lt_one n).le⟩

theorem weight_le_one (x : Delta n) (i : Fin (n+1)) : x.weights i ≤ 1 :=
  (Finset.single_le_sum (fun j _ => x.weights_nonneg j) (Finset.mem_univ i)).trans_eq x.total_of_fintype

def opposite (x : Delta (n+1)) : Delta (n+1) :=
  baryPoint (fun i => (1-x.weights i)*((n:ℝ)+1)⁻¹)
    (fun i => mul_nonneg (sub_nonneg.mpr (weight_le_one x i)) (by positivity)) (by
      rw [← Finset.sum_mul,Finset.sum_sub_distrib,x.total_of_fintype]
      simp [show (n:ℝ)+1 ≠ 0 by positivity])

theorem center_eq (x : Delta (n+1)) : center (n+1) = line (fraction (n+1)) x (opposite x) := by
  ext i
  simp only [center,simplex_line,fraction,ratio,opposite,bary_weights,Nat.cast_add,Nat.cast_one]
  field_simp
  ring

def Width (σ : Simp (Delta p) n) (D : ℝ) : Prop :=
  ∀ x y i, (σ x).weights i - (σ y).weights i ≤ D

theorem width_nonneg {σ : Simp (Delta p) n} (h : Width σ D) : 0 ≤ D := by
  simpa using h (.single 0) (.single 0) 0

theorem width_one (σ : Simp (Delta p) n) : Width σ 1 :=
  fun x y i => (sub_le_self _ ((σ y).weights_nonneg i)).trans (weight_le_one (σ x) i)

theorem width_center {σ : Simp (Delta p) (n+1)} (hf : Flat σ) (h : Width σ D) (hk : n+1 ≤ k)
    (x : Delta (n+1)) (i : Fin (p+1)) :
    (σ (center (n+1))).weights i - (σ x).weights i ≤ ratio k * D ∧
      (σ x).weights i - (σ (center (n+1))).weights i ≤ ratio k * D := by
  have hle := mul_le_mul_of_nonneg_right (ratio_mono hk) (width_nonneg h)
  have h₁ := mul_le_mul_of_nonneg_left (h (opposite x) x i) (ratio_nonneg (n+1))
  have h₂ := mul_le_mul_of_nonneg_left (h x (opposite x) i) (ratio_nonneg (n+1))
  rw [center_eq x,hf.linear,simplex_line]
  change (1-ratio (n+1))*_ + ratio (n+1)*_ - _ ≤ _ ∧
    _ - ((1-ratio (n+1))*_ + ratio (n+1)*_) ≤ _
  constructor <;> linarith

private theorem mix_sub (t : unitInterval) {a b c : ℝ} (h : a-c ≤ D) (h' : b-c ≤ D) :
    (1-t.val)*a + t.val*b - c ≤ D := by
  linarith [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr t.2.2),mul_le_mul_of_nonneg_left h' t.2.1]

private theorem sub_mix (t : unitInterval) {a b c : ℝ} (h : c-a ≤ D) (h' : c-b ≤ D) :
    c - ((1-t.val)*a + t.val*b) ≤ D := by
  linarith [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr t.2.2),mul_le_mul_of_nonneg_left h' t.2.1]

theorem width_cone {σ : Simp (Delta p) n} {a : Delta p} (hw : Width σ D)
    (h : ∀ x i, a.weights i - (σ x).weights i ≤ D ∧ (σ x).weights i - a.weights i ≤ D) :
    Width (cone a σ) D := by
  intro x y i
  obtain ⟨s,x,rfl⟩ := join_surj x
  obtain ⟨t,y,rfl⟩ := join_surj y
  rw [cone_join,cone_join,simplex_line,simplex_line]
  exact mix_sub s (sub_mix t (by simpa using width_nonneg hw) (h y i).1)
    (sub_mix t (h x i).2 (hw x y i))

end Chains

end SharpPeriods.Cycles
