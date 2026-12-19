module

public import PeriodRoots.Translation
public import PeriodRoots.Projectors

@[expose] public section

/-!
# Divided differences between roots
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Roots

open scoped BigOperators

open SharpLN.LN SharpPeriods.Exponential Finset MvPolynomial SharpPeriods.Horizontal

variable {r : ℕ} (z v : Space r) (s : Finset (Fin r)) (i j : Fin r)

def factors := ∏ k ∈ s, root (z k)

theorem factor_out (h : i ∈ s) : factors z s = root (z i) * factors z (s.erase i) :=
  (mul_prod_erase s _ h).symm

def basis (z : Space r) (i : Fin r) : CP 1 := factors z (univ.erase i)

def doubleOmit (z : Space r) (i j : Fin r) : CP 1 := factors z ((univ.erase i).erase j)

theorem doubleOmit_symm : doubleOmit z i j = doubleOmit z j i := by
  unfold doubleOmit
  congr 1
  ext k
  simp [and_comm]

theorem basis_factor (h : j ≠ i) : basis z i = root (z j) * doubleOmit z i j :=
  factor_out z _ j (mem_erase.mpr ⟨h,mem_univ j⟩)

theorem difference : basis z i - basis z j = C (z i - z j) * doubleOmit z i j := by
  by_cases h : i = j
  · subst j
    simp
  rw [basis_factor z i j (Ne.symm h),basis_factor z j i h,doubleOmit_symm z j i,map_sub]
  unfold root
  ring

def spread := C (v i - v j) * doubleOmit z i j

theorem spread_zero : spread z v i i = 0 := by simp [spread]

theorem spread_eq (hz : Function.Injective z) :
    spread z v i j = ((v i - v j) / (z i - z j)) • (basis z i - basis z j) := by
  by_cases h : i = j
  · subst j
    simp [spread_zero]
  rw [difference,smul_eq_C_mul,← mul_assoc,← map_mul,div_mul_cancel₀ _ (sub_ne_zero.mpr (hz.ne h))]
  rfl

def progress (u : ℂ) :=
  ∑ j ∈ s, C (u - v j) * factors z (s.erase j)

theorem progress_basis : progress z v (univ.erase i) (v i) = ∑ j, spread z v i j := by
  change (∑ j ∈ univ.erase i, spread z v i j) = _
  rw [← sum_erase_add _ _ (mem_univ i),spread_zero,add_zero]

theorem spread_product (hj : j ∈ s) :
    basis z i * (C (v i - v j) * factors z (s.erase j)) =
      spread z v i j * factors z s := by
  by_cases h : j = i
  · subst j
    simp [spread_zero]
  rw [factor_out z s j hj,basis_factor z i j h]
  unfold spread
  ring

theorem progress_product :
    basis z i * progress z v s (v i) = (∑ j ∈ s, spread z v i j) * factors z s := by
  unfold progress
  rw [mul_sum,sum_mul]
  exact sum_congr rfl (fun j hj => spread_product z v s i j hj)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x t : E} {Z : E → Space r}

theorem Shifted.roots (u : ℂ) (h : DifferentiableAt ℝ Z x) :
    Shifted x t u (fun y => factors (Z y) s)
      (progress (Z x) (fderiv ℝ Z x t) s u) := by
  apply Shifted.product
  intro k _
  rw [← dot_apply h k]
  exact Shifted.factor (differentiableAt_pi.mp h k)

theorem Shifted.basis (h : DifferentiableAt ℝ Z x) :
    Shifted x t (fderiv ℝ Z x t i) (fun y => Roots.basis (Z y) i)
      (∑ j, spread (Z x) (fderiv ℝ Z x t) i j) := by
  rw [← progress_basis]
  exact Shifted.roots _ _ h

end SharpPeriods.Roots
