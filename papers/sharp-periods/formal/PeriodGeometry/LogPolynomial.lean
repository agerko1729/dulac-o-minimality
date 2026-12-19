module

public import PeriodGeometry.MatrixExp
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Inverting the truncated exponential modulo a power

Starting with zero, subtract the error at each order. All terms
after the linear term change only at the following order. This
constructs the nilpotent part of the logarithm on any primary block.
-/

noncomputable section

set_option autoImplicit false

open Polynomial

namespace SharpPeriods.Exponential

abbrev Poly := Polynomial ℂ

def truncated (k : ℕ) (P : Poly) : Poly :=
  ∑ j ∈ Finset.range k, C ((j.factorial : ℂ)⁻¹) * P^j

theorem truncated_succ (k : ℕ) (P : Poly) :
    truncated (k+1) P = truncated k P + C ((k.factorial : ℂ)⁻¹) * P^k :=
  Finset.sum_range_succ _ _

private theorem high_order {Z W A B : Poly} (hA : Z ∣ A) (hB : Z ∣ B) (h : W ∣ A-B)
    (k : ℕ) : W*Z ∣ A^(k+2)-B^(k+2) := by
  have h₁ : W ∣ A^(k+1)-B^(k+1) := h.trans (sub_dvd_pow_sub_pow ..)
  have h₂ : Z ∣ B^(k+1) := hB.trans (dvd_pow_self B (by omega))
  have he : A^(k+2)-B^(k+2) = (A^(k+1)-B^(k+1))*A + (A-B)*B^(k+1) := by
    rw [show k+2 = (k+1)+1 by omega, pow_succ A (k+1), pow_succ B (k+1)]
    ring
  rw [he]
  exact dvd_add (mul_dvd_mul h₁ hA) (mul_dvd_mul h h₂)

private theorem first_order {Z W A B : Poly} (hA : Z ∣ A) (hB : Z ∣ B) (h : W ∣ A-B)
    (k : ℕ) : W*Z ∣ truncated (k+2) A - truncated (k+2) B - (A-B) := by
  induction k with
  | zero => simp [truncated, Finset.sum_range_succ]
  | succ k ih =>
    let c := C (((k+2).factorial : ℂ)⁻¹)
    have he : truncated (k+1+2) A - truncated (k+1+2) B - (A-B) =
        (truncated (k+2) A - truncated (k+2) B - (A-B)) + c*(A^(k+2)-B^(k+2)) := by
      rw [show k+1+2 = (k+2)+1 by omega, truncated_succ (k+2), truncated_succ (k+2)]
      unfold c
      ring
    rw [he]
    exact dvd_add ih (dvd_mul_of_dvd_right (high_order hA hB h k) _)

theorem truncated_inverse {Z G : Poly} (h : Z ∣ G-1) (k : ℕ) :
    ∃ A : Poly, Z ∣ A ∧ Z^(k+1) ∣ truncated (k+1) A - G := by
  induction k with
  | zero =>
    refine ⟨0, dvd_zero _, ?_⟩
    simpa [truncated] using dvd_neg.mpr h
  | succ k ih =>
    obtain ⟨A,hA,he⟩ := ih
    let E := truncated (k+2) A - G
    have hE : Z^(k+1) ∣ E := by
      unfold E
      rw [show k+2 = (k+1)+1 by omega, truncated_succ, add_sub_right_comm]
      exact dvd_add he (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hA _) _)
    have hB : Z ∣ A-E := dvd_sub hA ((dvd_pow_self Z (by omega)).trans hE)
    have hdiff : Z^(k+1) ∣ (A-E)-A := by simpa using dvd_neg.mpr hE
    have hh := first_order hB hA hdiff k
    refine ⟨A-E,hB,?_⟩
    change Z^((k+1)+1) ∣ truncated (k+2) (A-E) - G
    rw [pow_succ]
    convert hh using 1
    unfold E
    ring

end SharpPeriods.Exponential