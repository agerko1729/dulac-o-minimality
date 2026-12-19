module

public import SharpLN.AnnularSlice
public import SharpLN.AnnularCharts
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A single normalized strip chart

The first coordinate of §4.2 may be any Euler coordinate. A chart
is an invertible affine map. In that coordinate its slope contains
the strip scale. In the other coordinates normalization is by the
common counting radius. Both factors are nonzero. Only the second
one enters the rescaled inner radii.
-/

namespace SharpLN.Annular

open SharpLN.AnnularRecursion

noncomputable section

set_option autoImplicit false

variable {ι : Type*}

/-- Centers allowed for covering a normalized strip, including its ends. -/
def centers (A : Product ι) (i : ι) (B : ℕ) (ρ : ℝ) : Set ℂ :=
  {u | Real.exp (-1) ≤ ‖u‖ ∧ ‖u‖ ≤ 1 ∧ A.inner i / (ρ * ‖u‖) ≤ 1 + 2 * margin B}

/-- Data of one chart, with no lower bound on the strip scale. -/
structure Strip (A : Product ι) (B : ℕ) where
  i : ι
  hi : i ∈ A.euler
  size : 2 ≤ B
  ρ : ℝ
  positive : 0 < ρ
  upper : ρ ≤ 1 + 2 * margin B
  u₀ : ℂ
  center : u₀ ∈ centers A i B ρ

namespace Strip

variable {A : Product ι} {B : ℕ} (S : Strip A B)

/-- Radius of a normalized disc in the cover. -/
def β (B : ℕ) : ℝ := margin B / 10

/-- Uniform extension ratio for the normalized chain. -/
def Λ (B : ℕ) : ℝ := 1 + margin B / 8

/-- Counting radius in the remaining coordinates. -/
def R (B : ℕ) : ℝ := 1 + margin B

theorem β_pos (hB : 2 ≤ B) : 0 < β B := div_pos (margin_pos hB) (by norm_num)
theorem Λ_gt (hB : 2 ≤ B) : 1 < Λ B := by unfold Λ; linarith [margin_pos hB]
theorem R_ge (hB : 2 ≤ B) : 1 ≤ R B := by unfold R; linarith [margin_pos hB]
theorem R_pos (hB : 2 ≤ B) : 0 < R B := zero_lt_one.trans_le (R_ge hB)
theorem RΛ_bound (hB : 2 ≤ B) : R B * Λ B ≤ 1 + 3 * margin B := by
  unfold R Λ
  nlinarith [margin_pos hB, margin_small hB]

variable [DecidableEq ι]

/-- Replace precisely one annular coordinate by an ordinary one. -/
def source : Product ι where
  euler := A.euler.erase S.i
  inner j := A.inner j / R B ^ 2
  nonneg j hj := div_nonneg (A.nonneg j (Finset.mem_of_mem_erase hj)) (sq_nonneg _)
  le_one j hj :=
    (div_le_one (sq_pos_of_pos (R_pos S.size))).mpr
      ((A.le_one j (Finset.mem_of_mem_erase hj)).trans (one_le_pow₀ (R_ge S.size)))

@[simp] theorem source_mem (j : ι) : j ∈ S.source.euler ↔ j ≠ S.i ∧ j ∈ A.euler :=
  Finset.mem_erase

theorem source_card : S.source.euler.card = A.euler.card - 1 :=
  Finset.card_erase_of_mem S.hi

def offset (j : ι) : ℂ := if j = S.i then (S.ρ : ℂ) * S.u₀ else 0
def slope (j : ι) : ℂ := if j = S.i then (S.ρ : ℂ) * β B else (R B : ℂ)

def chart (z : ι → ℂ) (j : ι) : ℂ := S.offset j + S.slope j * z j
def back (y : ι → ℂ) (j : ι) : ℂ := (y j - S.offset j) / S.slope j

/-- Normalized strip coordinate whose reciprocal will be a new entry. -/
def u (z : ι → ℂ) : ℂ := S.u₀ + (β B : ℂ) * z S.i

theorem slope_ne (j : ι) : S.slope j ≠ 0 := by
  unfold slope
  split
  · exact mul_ne_zero (by exact_mod_cast S.positive.ne') (by exact_mod_cast (β_pos S.size).ne')
  · exact_mod_cast (R_pos S.size).ne'

@[simp] theorem chart_back (y : ι → ℂ) : S.chart (S.back y) = y := by
  funext j
  simp [chart, back, mul_div_cancel₀ _ (S.slope_ne j)]

@[simp] theorem back_chart (z : ι → ℂ) : S.back (S.chart z) = z := by
  funext j
  simp [back, chart, S.slope_ne j]

theorem back_injective : Function.Injective S.back :=
  Function.LeftInverse.injective S.chart_back

theorem chart_i (z : ι → ℂ) : S.chart z S.i = (S.ρ : ℂ) * S.u z := by
  simp only [chart, offset, slope, ↓reduceIte, u]
  ring

theorem chart_other (z : ι → ℂ) {j : ι} (hj : j ≠ S.i) :
    S.chart z j = (R B : ℂ) * z j := by simp [chart, offset, slope, hj]

theorem norm_chart_i (z : ι → ℂ) : ‖S.chart z S.i‖ = S.ρ * ‖S.u z‖ := by
  rw [S.chart_i, norm_mul, Complex.norm_real, Real.norm_of_nonneg S.positive.le]

theorem norm_chart_other (z : ι → ℂ) {j : ι} (hj : j ≠ S.i) :
    ‖S.chart z j‖ = R B * ‖z j‖ := by
  rw [S.chart_other _ hj, norm_mul, Complex.norm_real, Real.norm_of_nonneg (R_pos S.size).le]

theorem back_i (y : ι → ℂ) :
    S.back y S.i = (y S.i / (S.ρ : ℂ) - S.u₀) / (β B : ℂ) := by
  simp only [back, offset, slope, ↓reduceIte]
  have hρ : (S.ρ : ℂ) ≠ 0 := by exact_mod_cast S.positive.ne'
  have hb : (β B : ℂ) ≠ 0 := by exact_mod_cast (β_pos S.size).ne'
  field_simp

/-- Control the full product and the new entry on the extension. -/
theorem chart_room {z : ι → ℂ} (hz : z ∈ S.source.P (Λ B)) :
    S.chart z ∈ A.P (1 + 3 * margin B) ∧ S.u z ≠ 0 ∧ ‖(S.u z)⁻¹‖ < 3 := by
  have hb := β_pos S.size
  have hr := R_pos S.size
  have hd : ‖S.u z - S.u₀‖ ≤ AnnularCharts.radius (margin B) := by
    rw [u, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hb.le]
    change β B * ‖z S.i‖ ≤ Λ B * β B
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (hz.1 _).le hb.le
  obtain ⟨hl, hd', ho, hi, hi'⟩ := AnnularCharts.strip_room
    (margin_pos S.size) (margin_small S.size) S.positive S.upper S.center.1 S.center.2.1
    S.center.2.2 hd
  have hpos : 0 < ‖S.u z‖ := by linarith
  refine ⟨⟨?_, ?_⟩, norm_pos_iff.mp hpos, hd'⟩
  · intro j
    by_cases hj : j = S.i
    · subst j; rwa [S.norm_chart_i]
    rw [S.norm_chart_other _ hj]
    exact (mul_lt_mul_of_pos_left (hz.1 _) hr).trans_le (RΛ_bound S.size)
  · intro j hj
    by_cases he : j = S.i
    · subst j
      rw [S.norm_chart_i]
      exact (div_lt_iff₀ (mul_pos S.positive hpos)).mp (hi.trans_lt hi')
    rw [S.norm_chart_other _ he]
    have hin := hz.2 j ((S.source_mem j).mpr ⟨he, hj⟩)
    change A.inner j / R B ^ 2 < Λ B * ‖z j‖ at hin
    calc
      A.inner j < Λ B * ‖z j‖ * R B ^ 2 := (div_lt_iff₀ (sq_pos_of_pos hr)).mp hin
      _ = (R B * Λ B) * (R B * ‖z j‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (RΛ_bound S.size) (by positivity)

def Covers (y : ι → ℂ) : Prop := ‖y S.i / (S.ρ : ℂ) - S.u₀‖ ≤ β B

theorem back_mem {y : ι → ℂ} (hy : y ∈ A.K (R B)) (hcov : S.Covers y) :
    S.back y ∈ S.source.K 1 := by
  have hr := R_pos S.size
  have hb := β_pos S.size
  have he (j : ι) (hj : j ≠ S.i) : ‖y j‖ = R B * ‖S.back y j‖ := by
    rw [← S.norm_chart_other _ hj, S.chart_back]
  refine ⟨?_, ?_⟩
  · intro j
    by_cases hj : j = S.i
    · subst j
      rw [S.back_i, norm_div, Complex.norm_real, Real.norm_of_nonneg hb.le]
      exact (div_le_one hb).mpr hcov
    have h := hy.1 j
    rw [he j hj] at h
    nlinarith
  · intro j hj
    obtain ⟨hne, heul⟩ := (S.source_mem j).mp hj
    obtain ⟨hp, hi⟩ := hy.2 j heul
    rw [he j hne] at hi
    refine ⟨?_, ?_⟩
    · intro hf
      have h := he j hne
      rw [hf, norm_zero, mul_zero] at h
      exact hp (norm_eq_zero.mp h)
    · change A.inner j / R B ^ 2 ≤ 1 * ‖S.back y j‖
      apply (div_le_iff₀ (sq_pos_of_pos hr)).mpr
      nlinarith only [hi]

/-- The column coefficients of the substitution. -/
theorem norm_slope (j : ι) : ‖S.slope j‖ ≤ 2 := by
  have h := margin_small S.size
  have hβ : β B ≤ 1 := by unfold β; linarith
  unfold slope
  split
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg S.positive.le, Complex.norm_real,
        Real.norm_of_nonneg (β_pos S.size).le]
    exact (mul_le_of_le_one_right S.positive.le hβ).trans (by linarith [S.upper])
  · rw [Complex.norm_real, Real.norm_of_nonneg (R_pos S.size).le]
    unfold R
    linarith

theorem norm_offset (j : ι) : ‖S.offset j‖ ≤ 2 := by
  unfold offset
  split
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg S.positive.le]
    exact (mul_le_of_le_one_right S.positive.le S.center.2.1).trans
      (by linarith [S.upper, margin_small S.size])
  · simp

private theorem chart_update (z : ι → ℂ) (j : ι) (t : ℂ) :
    S.chart (Function.update z j t) =
      Function.update (S.chart z) j (S.offset j + S.slope j * t) := by
  funext k
  by_cases hk : k = j
  · subst k; simp [chart]
  · simp [chart, hk]

/-- A single auxiliary chain entry. -/
def invU (z : ι → ℂ) : ℂ := (S.u z)⁻¹

theorem D_invU (j : ι) (z : ι → ℂ) (hu : S.u z ≠ 0) :
    S.source.D j S.invU z = if j = S.i then -(β B : ℂ) * S.invU z ^ 2 else 0 := by
  by_cases he : j = S.i
  · subst j
    have hd : HasDerivAt (fun t => (S.u₀ + (β B : ℂ) * t)⁻¹)
        (-(β B : ℂ) * S.invU z ^ 2) (z S.i) := by
      have h := (hasDerivAt_const_mul (x := z S.i) (β B : ℂ)).const_add S.u₀
      have ht := (AnnularCharts.reciprocal_derivative hu).comp (z S.i) h
      refine ht.congr_deriv ?_
      unfold invU
      ring
    simpa [Product.D, invU, u] using hd.deriv
  · simp [Product.D, he, invU, u, Function.update_of_ne (Ne.symm he)]

variable [Fintype ι]

theorem chart_diff (z : ι → ℂ) : DifferentiableAt ℂ S.chart z :=
  differentiableAt_pi.mpr fun j =>
    ((differentiableAt_apply j z).const_mul (S.slope j)).const_add (S.offset j)

omit [DecidableEq ι] in
theorem invU_diff (z : ι → ℂ) (hu : S.u z ≠ 0) : DifferentiableAt ℂ S.invU z :=
  (AnnularCharts.reciprocal_derivative hu).differentiableAt.comp z
    (((differentiableAt_apply S.i z).const_mul (β B : ℂ)).const_add S.u₀)

theorem chart_fderiv (z v : ι → ℂ) (j : ι) :
    fderiv ℂ S.chart z v j = S.slope j * v j := by
  change (ContinuousLinearMap.proj j ∘SL fderiv ℂ S.chart z) v = _
  rw [← fderiv_apply (S.chart_diff z)]
  simp only [chart]
  rw [fderiv_const_add, fderiv_const_mul (differentiableAt_apply _ z),
    (hasFDerivAt_apply (𝕜 := ℂ) j z).fderiv]
  rfl

theorem chart_fderiv_bijective (z : ι → ℂ) : Function.Bijective (fderiv ℂ S.chart z) := by
  constructor
  · intro x y h
    funext j
    have h' := congrFun h j
    rw [S.chart_fderiv, S.chart_fderiv] at h'
    exact mul_left_cancel₀ (S.slope_ne j) h'
  · intro x
    refine ⟨fun j => x j / S.slope j, funext fun j => ?_⟩
    rw [S.chart_fderiv]
    exact mul_div_cancel₀ _ (S.slope_ne j)

/-- The factor `ρ` cancels when replacing the Euler derivative.
All other Euler coordinates retain their derivative rules. -/
theorem chart_D (j : ι) (F : (ι → ℂ) → ℂ) (z : ι → ℂ)
    (hf : DifferentiableAt ℂ F (S.chart z)) (hu : S.u z ≠ 0) :
    S.source.D j (fun y => F (S.chart y)) z =
      (if j = S.i then (β B : ℂ) * S.invU z else if j ∈ A.euler then 1 else (R B : ℂ)) *
      A.D j F (S.chart z) := by
  have h := (coordinate_diff hf j).hasDerivAt
  have hd := (h.comp (z j) ((hasDerivAt_const_mul (S.slope j)).const_add (S.offset j))).deriv
  simp only [Function.comp_def] at hd
  have he : (if j ∈ S.source.euler then z j else 1) * S.slope j =
      (if j = S.i then (β B : ℂ) * S.invU z else if j ∈ A.euler then 1 else (R B : ℂ)) *
      (if j ∈ A.euler then S.chart z j else 1) := by
    by_cases hji : j = S.i
    · subst j
      simp only [slope, invU, source_mem, ne_eq, not_true_eq_false, false_and,
        ↓reduceIte, S.hi, one_mul, S.chart_i]
      field_simp
    · by_cases hj : j ∈ A.euler <;> simp [hji, hj, slope, S.chart_other _ hji, mul_comm]
  unfold Product.D
  simp only [S.chart_update]
  rw [hd, mul_comm _ (S.slope j), ← mul_assoc, he, mul_assoc]


end Strip

end

end SharpLN.Annular
