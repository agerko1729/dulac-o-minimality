module

public import PeriodGeometry.Triangular
public import PeriodGeometry.Matrices

@[expose] public section

/-!
# Uniformly normalizing the right action

After simultaneous triangularization, scale the successive basis
vectors by increasing powers of a sufficiently small nonzero real
number. Every entry of every right logarithm then has modulus at
most one. The choice of basis need not have bounded coefficients.
-/

noncomputable section

set_option autoImplicit false

open Matrix Set SharpPeriods.Boxes

namespace SharpPeriods.Exponential

variable {s r : ℕ}

private def dilate {a : ℝ} (h : a ≠ 0) : (Mat r)ˣ where
  val := diagonal (fun i => (a : ℂ)^i.val)
  inv := diagonal (fun i => ((a : ℂ)^i.val)⁻¹)
  val_inv := by
    rw [diagonal_mul_diagonal]
    simp [h]
  inv_val := by
    rw [diagonal_mul_diagonal]
    simp [h]

private theorem dilate_entry {a : ℝ} (h : a ≠ 0) (X : Mat r) (i j : Fin r) :
    conjugate (dilate h) X i j = ((a : ℂ)^i.val)⁻¹ * X i j * (a : ℂ)^j.val := by
  change (Matrix.diagonal (fun i : Fin r => ((a : ℂ)^i.val)⁻¹) * X *
    Matrix.diagonal (fun j : Fin r => (a : ℂ)^j.val)) i j = _
  rw [mul_diagonal, diagonal_mul]

private theorem dilate_norm {a : ℝ} (ha : 0 < a) (X : Mat r) {i j : Fin r} (h : i ≤ j) :
    ‖conjugate (dilate ha.ne') X i j‖ = a^(j.val-i.val) * ‖X i j‖ := by
  rw [dilate_entry, norm_mul, norm_mul, norm_inv, norm_pow, norm_pow, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos ha, pow_sub₀ _ ha.ne' h]
  ring

theorem conjugate.unitSpectrum (U : (Mat r)ˣ) {X : Mat r} (h : UnitSpectrum X) :
    UnitSpectrum (conjugate U X) := fun _ ha => h _ (conjugate.spectrum U X ha)

theorem normalize (M : Fin s → Mat r) (hc : Commuting M) (he : ∀ i, UnitSpectrum (M i)) :
    ∃ U : (Mat r)ˣ, ∀ k i j, ‖conjugate U (M k) i j‖ ≤ 1 := by
  obtain ⟨V,hV⟩ := triangularize M hc
  let X := fun i => conjugate V (M i)
  have hd (k i) : ‖X k i i‖ ≤ 1 := by
    obtain ⟨hi, hu⟩ := conjugate.unitSpectrum V (he k) _ (diagonal_eigenvalue (hV k) i)
    have hh : X k i i = ((X k i i).re : ℂ) := Complex.ext rfl hi
    rw [hh, Complex.norm_real, Real.norm_eq_abs]
    exact hu
  let f := fun v : Fin s × Fin r × Fin r => ‖X v.1 v.2.1 v.2.2‖
  obtain ⟨b,hb⟩ := (finite_range f).bddAbove
  let a := (max b 1)⁻¹
  have ha : 0 < a := by unfold a; positivity
  have ha' : a ≤ 1 := inv_le_one_of_one_le₀ (le_max_right _ _)
  refine ⟨V * dilate ha.ne',fun k i j => ?_⟩
  rw [conjugate.compose]
  change ‖conjugate (dilate ha.ne') (X k) i j‖ ≤ 1
  rcases lt_trichotomy i j with h | rfl | h
  · rw [dilate_norm ha _ h.le]
    have h₁ : a^(j.val-i.val) ≤ a := by
      simpa only [pow_one] using pow_le_pow_of_le_one ha.le ha' (show 1 ≤ j.val-i.val by omega)
    have h₂ : ‖X k i j‖ ≤ max b 1 := (hb (mem_range_self (k,i,j))).trans (le_max_left _ _)
    exact (mul_le_mul h₁ h₂ (norm_nonneg _) ha.le).trans_eq (inv_mul_cancel₀ (by positivity))
  · simpa only [dilate_norm ha _ le_rfl, Nat.sub_self, pow_zero, one_mul] using hd k i
  · have h0 : X k i j = 0 := hV k h
    simp [dilate_entry, h0]

end SharpPeriods.Exponential
