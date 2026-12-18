module
public import PuiseuxQuestion
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Analytic.Constructions

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Speissegger.Puiseux
set_option autoImplicit false

variable {x : ℝ}

@[simp] theorem H_zero (x : ℝ) : H 0 x = 1 := by simp [H]
@[simp] theorem H_one (x : ℝ) : H 1 x = x := by simp [H]
theorem H_pos (hx : 0 < x) (r : ℚ) : 0 < H r x := Real.rpow_pos_of_pos hx _
theorem H_ne (hx : 0 < x) (r : ℚ) : H r x ≠ 0 := (H_pos hx r).ne'
theorem H_add (hx : 0 < x) (r s : ℚ) : H (r+s) x = H r x * H s x := by
  simp [H,Real.rpow_add hx]
theorem H_sub (hx : 0 < x) (r s : ℚ) : H (r-s) x = H r x / H s x := by
  simp [H,Real.rpow_sub hx]
theorem H_neg (hx : 0 < x) (r : ℚ) : H (-r) x = (H r x)⁻¹ := by
  simp [H,Real.rpow_neg hx.le]
theorem H_mul (hx : 0 < x) (r s : ℚ) : H (r*s) x = H s (H r x) := by
  simp [H,Real.rpow_mul hx.le]
theorem H_nat (hx : 0 < x) (r : ℚ) (k : ℕ) : H (r*k) x = H r x ^ k := by
  rw [H_mul hx]
  simp [H]
theorem H_lim {r : ℚ} (hr : 0 < r) : Tendsto (H r) (𝓝[>] 0) (𝓝 0) := by
  have hh : 0 < (r:ℝ) := by exact_mod_cast hr
  have ht := (Real.continuousAt_rpow_const 0 (r:ℝ) (.inr hh.le)).tendsto
  rw [Real.zero_rpow hh.ne'] at ht
  exact ht.mono_left nhdsWithin_le_nhds

theorem H_deriv (hx : 0 < x) (r : ℚ) : HasDerivAt (H r) ((r:ℝ) * H r x / x) x := by
  unfold H
  simpa [Real.rpow_sub_one hx.ne',mul_div_assoc] using
    Real.hasDerivAt_rpow_const (p := (r:ℝ)) (.inl hx.ne')

/-- Two positive rational rates are positive integral multiples of one rate. -/
theorem common {r s : ℚ} (hr : 0 < r) (hs : 0 < s) :
    ∃ (t : ℚ) (m n : ℕ), 0 < t ∧ 0 < m ∧ 0 < n ∧ r = t*m ∧ s = t*n := by
  let q := r / s
  have hq : 0 < q := div_pos hr hs
  have hm : 0 < q.num := Rat.num_pos.mpr hq
  have hn : 0 < (q.den:ℚ) := by exact_mod_cast q.den_pos
  refine ⟨s/q.den,q.num.toNat,q.den,div_pos hs hn,by omega,q.den_pos,?_,?_⟩
  · have he : (q.num.toNat:ℚ) = q.num := by exact_mod_cast Int.toNat_of_nonneg hm.le
    rw [he,div_mul_eq_mul_div,mul_div_assoc,q.num_div_den]
    exact (mul_div_cancel₀ r hs.ne').symm
  · exact (div_mul_cancel₀ s hn.ne').symm

end Speissegger.Puiseux
