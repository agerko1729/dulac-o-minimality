module

public import SharpLN.WallProducts
public import SharpLN.LogNoetherian
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Adding a logarithmic coordinate over a refined prefix

The estimates of §5.2 of the manuscript on the log moduli of
the extended radii are inputs. The construction works uniformly
over all ordinary parameters. The enlarged images lie inside
the *actual* extended fibers, while the counting images cover
the original fibers. Both conclusions hold with no lower bound
on the moduli or on the widths of the fibers.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN.Walls

noncomputable section

open MonomialChart LN

variable {n m : ℕ} {α : Type*}

def Wall.shift (W : Wall n) (c : ℝ) : Wall n := ⟨W.intercept + c, W.slope⟩

@[simp] theorem Wall.eval_shift (W : Wall n) (c : ℝ) (x : Base n) :
    (W.shift c).eval x = W.eval x + c := by simp [shift, eval, add_right_comm]

/-- A logarithmic fiber of the original cell. For punctures,
the inner function and approximating wall are unused. -/
structure Radii (m : ℕ) where
  annulus : Bool
  outer : Space m → ℂ
  inner : Space m → ℂ

namespace Radii

variable (R : Radii m)

def fiber : Fiber m :=
  if R.annulus then .annulus R.inner R.outer else .punctured R.outer

def region (e : Edges n) (O I : Wall n) : Set (Point n) :=
  {x | x.1 ∈ rectangle e ∧ x.2 ≤ O.eval x.1 ∧ (R.annulus → I.eval x.1 ≤ x.2)}

theorem cover (e : Edges n) (O I : Wall n) {M : ℤ}
    (hM : 0 ≤ M) (ho : ∀ i, |O.slope i| ≤ M) (hi : ∀ i, |I.slope i| ≤ M)
    (hp : R.annulus → ∀ x ∈ rectangle e, I.eval x < O.eval x) :
    ∃ D : Labels n → Patch n (bound n M), (⋃ i, (D i).domain.image) = R.region e O I := by
  by_cases hr : R.annulus
  · obtain ⟨D, hD⟩ := between_cover e O I hM ho hi (hp hr)
    refine ⟨fun i => (D i).patch, hD.trans ?_⟩
    ext x
    simp [region, between, hr, and_comm]
  · obtain ⟨D, hD⟩ := below_cover e O hM ho
    refine ⟨fun _ => D.patch, ?_⟩
    change (⋃ _i : Labels n, D.image) = _
    rw [Set.iUnion_const, hD]
    ext x
    simp [region, below, hr]

theorem ordered {z : Space m} (h : R.fiber.orderedAt z) :
    0 < ‖R.outer z‖ ∧ (R.annulus → 0 < ‖R.inner z‖ ∧ ‖R.inner z‖ < ‖R.outer z‖) := by
  by_cases ha : R.annulus
  · simp only [fiber, ite_eq_left ha, Fiber.orderedAt] at h
    exact ⟨h.1.trans h.2, fun _ => h⟩
  · simp only [fiber, ite_eq_right ha, Fiber.orderedAt] at h
    exact ⟨norm_pos_iff.mpr h, fun hh => (ha hh).elim⟩

theorem contains {z : Space m} {t : ℂ} (h : R.fiber.contains z t) :
    t ≠ 0 ∧ ‖t‖ < ‖R.outer z‖ ∧ (R.annulus → ‖R.inner z‖ < ‖t‖) := by
  by_cases ha : R.annulus
  · simp only [fiber, ite_eq_left ha, Fiber.contains] at h
    exact ⟨norm_pos_iff.mp ((norm_nonneg _).trans_lt h.1), h.2, fun _ => h.1⟩
  · simp only [fiber, ite_eq_right ha, Fiber.contains] at h
    exact ⟨h.1, h.2, fun hh => (ha hh).elim⟩

theorem extended {δ : ℝ} (hδ : 0 < δ) {z : Space m} {t : ℂ}
    (h : R.fiber.orderedAt z) (ht : t ≠ 0)
    (ho : Real.log ‖t‖ < Real.log ‖R.outer z‖ - Real.log δ)
    (hi : R.annulus → Real.log ‖R.inner z‖ + Real.log δ < Real.log ‖t‖) :
    (R.fiber.extend δ).contains z t := by
  obtain ⟨hr, hl⟩ := R.ordered h
  have h₁ : ‖t‖ < ‖R.outer z / (δ : ℂ)‖ := by
    rw [norm_div, Complex.norm_of_nonneg hδ.le]
    rw [← Real.log_div hr.ne' hδ.ne'] at ho
    exact (Real.log_lt_log_iff (norm_pos_iff.mpr ht) (div_pos hr hδ)).mp ho
  by_cases ha : R.annulus
  · simp only [fiber, ite_eq_left ha, Fiber.extend, Fiber.contains]
    refine ⟨?_, h₁⟩
    rw [norm_mul, Complex.norm_of_nonneg hδ.le, mul_comm]
    have hp := (hl ha).1
    have h₂ := hi ha
    rw [← Real.log_mul hp.ne' hδ.ne'] at h₂
    exact (Real.log_lt_log_iff (mul_pos hp hδ) (norm_pos_iff.mpr ht)).mp h₂
  · simp only [fiber, ite_eq_right ha, Fiber.extend, Fiber.contains]
    exact ⟨ht, h₁⟩

end Radii

/-- The two integer affine approximants from §5.2 are for the
*extended* radii. All remaining ordinary disc variables are
parameters. The prefix map may depend on every variable. -/
structure Approximation (R : Radii m) (e : Edges n) (φ : α → Space n → Space m)
    (M : ℤ) (δ h τ : ℝ) where
  outer : Wall n
  inner : Wall n
  outer_bound : ∀ j, |outer.slope j| ≤ M
  inner_bound : ∀ j, |inner.slope j| ≤ M
  ordered : ∀ a z, z ∈ (logarithmic e).P (Real.exp h) → R.fiber.orderedAt (φ a z)
  outer_error : ∀ a z, z ∈ (logarithmic e).P (Real.exp h) →
    |Real.log ‖R.outer (φ a z) / (δ : ℂ)‖ - outer.eval (-logs z)| < τ
  inner_error : R.annulus → ∀ a z, z ∈ (logarithmic e).P (Real.exp h) →
    |Real.log ‖(δ : ℂ) * R.inner (φ a z)‖ - inner.eval (-logs z)| < τ

namespace Approximation

variable {R : Radii m} {e : Edges n} {φ : α → Space n → Space m} {M : ℤ} {δ h τ : ℝ}
  (A : Approximation R e φ M δ h τ)

def high := A.outer.shift (Real.log δ + 2 * τ)
def low := A.inner.shift (-Real.log δ - 2 * τ)

theorem high_eval (hd : 0 < δ) (a : α) {z : Space n} (hz : z ∈ (logarithmic e).P (Real.exp h)) :
    Real.log ‖R.outer (φ a z)‖ + τ < A.high.eval (-logs z) ∧
      A.high.eval (-logs z) < Real.log ‖R.outer (φ a z)‖ + 3 * τ := by
  have hp := (R.ordered (A.ordered a z hz)).1
  have he := A.outer_error a z hz
  rw [norm_div, Complex.norm_of_nonneg hd.le, Real.log_div hp.ne' hd.ne', abs_lt] at he
  rw [high, Wall.eval_shift]
  constructor <;> linarith

theorem low_eval (hd : 0 < δ) (ha : R.annulus) (a : α) {z : Space n}
    (hz : z ∈ (logarithmic e).P (Real.exp h)) :
    Real.log ‖R.inner (φ a z)‖ - 3 * τ < A.low.eval (-logs z) ∧
      A.low.eval (-logs z) < Real.log ‖R.inner (φ a z)‖ - τ := by
  have hp := ((R.ordered (A.ordered a z hz)).2 ha).1
  have he := A.inner_error ha a z hz
  rw [norm_mul, Complex.norm_of_nonneg hd.le, Real.log_mul hd.ne' hp.ne', abs_lt] at he
  rw [low, Wall.eval_shift]
  constructor <;> linarith

theorem separated (hd : 0 < δ) (hh : 0 < h) (a : α) (ha : R.annulus)
    (x : Base n) (hx : x ∈ rectangle e) : A.low.eval x + 2 * τ < A.high.eval x := by
  let z := positive (-x)
  have he : -logs z = x := by simp [z]
  have hz : z ∈ (logarithmic e).K 1 := (mem_counting _ _).mpr
    ⟨fun i => by simp [z, positive], show -logs z ∈ rectangle e from he.symm ▸ hx⟩
  have hb := (logarithmic e).K_subset_P (Real.one_lt_exp_iff.mpr hh) hz
  have h₁ := (A.low_eval hd ha a hb).2
  have h₂ := (A.high_eval hd a hb).1
  rw [he] at h₁ h₂
  obtain ⟨hp, hlt⟩ := (R.ordered (A.ordered a z hb)).2 ha
  linarith [Real.log_lt_log hp hlt]

theorem region_mem (hd : 0 < δ) (hh : 0 < h) (ht : 0 < τ) (a : α)
    {z : Index n → ℂ} (hb : base z ∈ (logarithmic e).K 1)
    (hy : R.fiber.contains (φ a (base z)) (z none)) :
    (∀ i, z i ≠ 0) ∧ target (logs z) ∈ R.region e A.high A.low := by
  obtain ⟨hn, hx⟩ := (mem_counting _ _).mp hb
  obtain ⟨hv, ho, hi⟩ := R.contains hy
  have hz := (logarithmic e).K_subset_P (Real.one_lt_exp_iff.mpr hh) hb
  refine ⟨fun i => by cases i with | some j => exact hn j | none => exact hv, hx, ?_, ?_⟩
  · change Real.log ‖z none‖ ≤ A.high.eval (-logs (base z))
    linarith [(A.high_eval hd a hz).1, Real.log_lt_log (norm_pos_iff.mpr hv) ho]
  · intro ha
    change A.low.eval (-logs (base z)) ≤ Real.log ‖z none‖
    have hp := ((R.ordered (A.ordered a (base z) hz)).2 ha).1
    linarith [(A.low_eval hd ha a hz).2, Real.log_lt_log hp (hi ha)]

theorem buffered (hM : 0 ≤ M) (hd : 0 < δ) (hh : 0 < h) (ht : 0 < τ)
    (hs : 4 * τ ≤ -Real.log δ) (U : Patch n (bound n M))
    (hU : U.domain.image ⊆ R.region e A.high A.low) {z : Index n → ℂ}
    (hz : z ∈ U.domain.product.P (Real.exp (margin n M h τ))) :
    let w := U.coords.map z
    base w ∈ (logarithmic e).P (Real.exp h) ∧
      ∀ a, (R.fiber.extend δ).contains (φ a (base w)) (w none) := by
  let w := U.coords.map z
  obtain ⟨hb, hn, y, hy, he⟩ := U.enlargement e (fun _ h => (hU h).1) hM hh ht hz
  obtain ⟨_, ho, hi⟩ := hU hy
  refine ⟨hb, fun a => R.extended hd (A.ordered a _ hb) hn ?_ ?_⟩
  · have h₁ := (abs_lt.mp (he A.high A.outer_bound)).2
    change Real.log ‖w none‖ - A.high.eval (-logs (base w)) - (y.2 - A.high.eval y.1) < τ at h₁
    have h₂ := (A.high_eval hd a hb).2
    dsimp only [w] at h₁
    linarith
  · intro ha
    have h₁ := (abs_lt.mp (he A.low A.inner_bound)).1
    change -τ < Real.log ‖w none‖ - A.low.eval (-logs (base w)) - (y.2 - A.low.eval y.1) at h₁
    have h₂ := (A.low_eval hd ha a hb).1
    dsimp only [w] at h₁
    linarith [hi ha]

include A in
/-- A single family of at most `1 + 3n` charts works for all
parameters. The positive lifts use only positive constants. -/
theorem charts [Nonempty α] (hM : 0 ≤ M) (hd : 0 < δ) (hh : 0 < h) (ht : 0 < τ)
    (hs : 4 * τ ≤ -Real.log δ) :
    ∃ D : Labels n → Patch n (bound n M),
      (∀ i z, z ∈ (D i).domain.product.P (Real.exp (margin n M h τ)) →
        let w := (D i).coords.map z
        base w ∈ (logarithmic e).P (Real.exp h) ∧
          ∀ a, (R.fiber.extend δ).contains (φ a (base w)) (w none)) ∧
      (∀ a z, base z ∈ (logarithmic e).K 1 → R.fiber.contains (φ a (base z)) (z none) →
        ∃ i, z ∈ (D i).coords.map '' (D i).domain.product.K 1) ∧
      (∀ a x, base (positive x) ∈ (logarithmic e).K 1 →
        R.fiber.contains (φ a (base (positive x))) (positive x none) →
        ∃ i v, positive v ∈ (D i).domain.product.K 1 ∧ (D i).coords.map (positive v) = positive x) := by
  obtain ⟨D, hD⟩ := R.cover e A.high A.low hM A.outer_bound A.inner_bound
    (fun ha x hx => by linarith [A.separated hd hh (Classical.arbitrary α) ha x hx])
  refine ⟨D, ?_, ?_, ?_⟩
  · intro i z hz
    apply A.buffered hM hd hh ht hs _ _ hz
    rw [← hD]
    exact Set.subset_iUnion (fun j => (D j).domain.image) i
  · intro a z hb hy
    obtain ⟨hn, hr⟩ := A.region_mem hd hh ht a hb hy
    rw [← hD] at hr
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hr
    exact ⟨i, (D i).lift hn hi⟩
  · intro a x hb hy
    have hr := (A.region_mem hd hh ht a hb hy).2
    rw [← hD, logs_positive] at hr
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hr
    exact ⟨i, (D i).lift_positive hi⟩

end Approximation

end

end SharpLN.Walls
