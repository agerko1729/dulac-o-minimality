module

public import SharpLN.StripCharts
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The two substitutions on a cut

The variable in the first copy is the angle or the real part. In
the second copy it is the radius or the imaginary part. There is
no second variable in the cut coordinate. Only the free radial
variables retain their Euler operators.
-/

namespace SharpLN.Annular

open SharpLN.AnnularRecursion

noncomputable section

set_option autoImplicit false

variable {ι : Type*}

def phaseRadius (B : ℕ) : ℝ := 1 + 3 * margin B

theorem radius_ge {B : ℕ} (hB : 2 ≤ B) : 1 ≤ phaseRadius B := by
  unfold phaseRadius
  linarith [margin_pos hB]

abbrev CutVar (i : ι) := ι ⊕ Rest i

def signI (p : Bool) : ℂ := if p then Complex.I else -Complex.I

@[simp] theorem signI_re (p : Bool) : (signI p).re = 0 := by cases p <;> simp [signI]
@[simp] theorem norm_signI (p : Bool) : ‖signI p‖ = 1 := by cases p <;> simp [signI]

/-- Use chart centers taken from the cut itself. -/
structure Phase (A : Product ι) (B : ℕ) (i : ι) where
  euler : i ∈ A.euler
  size : 2 ≤ B
  y : ι → ℂ
  hy : y ∈ A.K (phaseRadius B)

namespace Phase

open Strip (β Λ)
variable {A : Product ι} {B : ℕ} {i : ι} (S : Phase A B i) [DecidableEq ι]

def source : Product (CutVar i) where
  euler := (A.slice i (radius_ge S.size)).euler.map Function.Embedding.inr
  inner := Sum.elim (fun _ => 0) (A.slice i (radius_ge S.size)).inner
  nonneg k h := by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp h
    exact (A.slice i (radius_ge S.size)).nonneg j hj
  le_one k h := by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp h
    exact (A.slice i (radius_ge S.size)).le_one j hj

@[simp] theorem source_left (j : ι) : Sum.inl j ∉ S.source.euler := by simp [source]
@[simp] theorem source_right (j : Rest i) :
    Sum.inr j ∈ S.source.euler ↔ j.val ∈ A.euler := by simp [source]

theorem source_card : S.source.euler.card = A.euler.card - 1 := by
  rw [source, Finset.card_map, Product.slice, Finset.card_subtype]
  have h : A.euler.filter (fun j => j ≠ i) = A.euler.erase i := by ext j; simp [and_comm]
  rw [h, Finset.card_erase_of_mem S.euler]

theorem var_card [Fintype ι] (j : ι) : Fintype.card (CutVar j) = 2 * Fintype.card ι - 1 := by
  rw [Fintype.card_sum, rest_card]
  omega

def center (A : Product ι) (y : ι → ℂ) (j : ι) : ℝ :=
  if j ∈ A.euler then (y j).arg else (y j).re

def U (z : CutVar i → ℂ) (j : ι) : ℂ :=
  center A S.y j + (β B : ℂ) * z (.inl j)

def V (z : CutVar i → ℂ) (j : ι) : ℂ :=
  if h : j = i then (‖S.y i‖ : ℂ)
  else if j ∈ A.euler then (phaseRadius B : ℂ) * z (.inr ⟨j, h⟩)
  else (S.y j).im + (β B : ℂ) * z (.inr ⟨j, h⟩)

def turn (p : Bool) (z : CutVar i → ℂ) (j : ι) : ℂ := Complex.exp (signI p * S.U z j)

def chart (p : Bool) (z : CutVar i → ℂ) (j : ι) : ℂ :=
  if j ∈ A.euler then S.V z j * S.turn p z j else S.U z j + signI p * S.V z j

theorem affine_bound {z : CutVar i → ℂ} (hz : z ∈ S.source.P (Λ B)) (k : CutVar i) :
    ‖(β B : ℂ) * z k‖ ≤ AnnularCharts.radius (margin B) := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Strip.β_pos S.size).le, mul_comm]
  exact mul_le_mul_of_nonneg_right (hz.1 k).le (Strip.β_pos S.size).le

theorem u_bound {z : CutVar i → ℂ} (hz : z ∈ S.source.P (Λ B)) (j : ι) :
    ‖S.U z j - (center A S.y j : ℂ)‖ ≤ AnnularCharts.radius (margin B) := by
  rw [U, add_sub_cancel_left]
  exact S.affine_bound hz _

theorem radial_bound {z : CutVar i → ℂ} (hz : z ∈ S.source.P (Λ B)) {j : ι}
    (hj : j ∈ A.euler) :
    S.V z j ≠ 0 ∧ ‖S.V z j‖ ≤ phaseRadius B * Λ B ∧
      ‖(A.inner j : ℂ) / S.V z j‖ ≤ phaseRadius B * Λ B := by
  have ha := A.nonneg j hj
  have hr := zero_lt_one.trans_le (radius_ge S.size)
  have hΛ := Strip.Λ_gt S.size
  have hh : phaseRadius B ≤ phaseRadius B * Λ B := le_mul_of_one_le_right hr.le hΛ.le
  by_cases he : j = i
  · subst j
    obtain ⟨hne, hin⟩ := S.hy.2 i hj
    have hp := norm_pos_iff.mpr hne
    simp only [V, ↓reduceDIte, norm_div, Complex.norm_real, Real.norm_of_nonneg hp.le,
      Real.norm_of_nonneg ha]
    exact ⟨by exact_mod_cast hp.ne', (S.hy.1 i).trans hh, ((div_le_iff₀ hp).mpr hin).trans hh⟩
  let k : Rest i := ⟨j, he⟩
  have hmem := (S.source_right k).mpr hj
  have hin := hz.2 (.inr k) hmem
  have hp := norm_pos_iff.mpr (Product.nonzero hz hmem)
  change A.inner j / phaseRadius B ^ 2 < Λ B * ‖z (.inr k)‖ at hin
  have hinner := (div_lt_iff₀ (sq_pos_of_pos hr)).mp hin
  have hV : ‖S.V z j‖ = phaseRadius B * ‖z (.inr k)‖ := by
    simp [V, he, hj, k, Real.norm_of_nonneg hr.le]
  have hv : 0 < ‖S.V z j‖ := hV.symm ▸ mul_pos hr hp
  refine ⟨norm_pos_iff.mp hv, ?_, ?_⟩
  · rw [hV]
    exact mul_le_mul_of_nonneg_left (hz.1 _).le hr.le
  · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg ha, div_le_iff₀ hv, hV]
    nlinarith only [hinner]

theorem norm_cartesian (p : Bool) (t : ℂ) : ‖(t.re : ℂ) + signI p * t.im‖ = ‖t‖ := by
  cases p
  · have he : (t.re : ℂ) + signI false * t.im = star t := Complex.ext (by simp [signI])
      (by simp [signI])
    rw [he, norm_star]
  · have he : (t.re : ℂ) + signI true * t.im = t := Complex.ext (by simp [signI])
      (by simp [signI])
    rw [he]

theorem turn_norm (p : Bool) {z : CutVar i → ℂ} (hz : z ∈ S.source.P (Λ B)) (j : ι) :
    ‖S.turn p z j‖ ≤ 2 := by
  have h := (AnnularCharts.turn_bounds (signI_re p) (norm_signI p).le (S.u_bound hz j)).1
  have hb := margin_pos S.size
  have hu := margin_small S.size
  have hp := AnnularCharts.phase_room hb hu
  have he : 1 ≤ phaseRadius B * Λ B :=
    (radius_ge S.size).trans (le_mul_of_one_le_right (zero_le_one.trans (radius_ge S.size))
      (Strip.Λ_gt S.size).le)
  exact h.trans ((le_mul_of_one_le_left (Real.exp_pos _).le he).trans (hp.le.trans (by linarith)))

/-- Both substitutions land strictly inside the required product.
The fixed radius is allowed the same range as the free radii. -/
theorem chart_room (p : Bool) {z : CutVar i → ℂ} (hz : z ∈ S.source.P (Λ B)) :
    S.chart p z ∈ A.P (1 + 4 * margin B) := by
  have hp (j : ι) (hj : j ∈ A.euler) :
      S.chart p z j ≠ 0 ∧ ‖S.chart p z j‖ < 1 + 4 * margin B ∧
      ‖(A.inner j : ℂ) / S.chart p z j‖ < 1 + 4 * margin B := by
    obtain ⟨h₁, h₂, h₃⟩ := S.radial_bound hz hj
    rw [chart, ite_eq_left hj]
    exact AnnularCharts.polar_room (margin_pos S.size) (margin_small S.size) h₁ h₂ h₃
      (signI_re p) (norm_signI p).le (S.u_bound hz j)
  rw [A.mem_P_iff]
  refine ⟨?_, fun j hj => ⟨(hp j hj).1, (hp j hj).2.2⟩⟩
  intro j
  by_cases hj : j ∈ A.euler
  · exact (hp j hj).2.1
  have hji : j ≠ i := fun h => hj (h.symm ▸ S.euler)
  rw [chart, ite_eq_right hj]
  refine AnnularCharts.cartesian_room (margin_pos S.size) (margin_small S.size)
    (norm_signI p).le (u₀ := ((S.y j).re : ℂ)) (v₀ := ((S.y j).im : ℂ)) ?_ ?_ ?_
  · rw [norm_cartesian]
    exact S.hy.1 j
  · simpa only [center, ite_eq_right hj] using S.u_bound hz j
  · simp only [V, dite_eq_right hji, ite_eq_right hj, add_sub_cancel_left]
    exact S.affine_bound hz _

theorem in_extension [Fintype ι] {l : ℝ} {m : ℕ} (G : Chain A l m B)
    (p : Bool) {z : CutVar i → ℂ} (hz : z ∈ S.source.P (Λ B)) : S.chart p z ∈ A.P l :=
  A.K_subset_P (by linarith [extension_room S.size G.enlarged G.gap_le, margin_pos S.size])
    (A.P_subset_K _ (S.chart_room p hz))

end Phase

end

end SharpLN.Annular
