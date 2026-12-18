import Short.GraphStatement
import Short.TetrationGrowth
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic

/-!
# A real Abel seed gives a transexponential o-minimal structure

The real inverse argument follows that in Short.KneserReal. Positivity of
the derivative is supplied as real data, so this module has no dependency
on univalence or complex fundamental regions.
-/

noncomputable section

namespace Short.RealAbel

open Set Function Filter
open scoped Topology

structure IsCoordinate (A : ℝ → ℝ) : Prop where
  analytic : ∀ x, AnalyticAt ℝ A x
  normalized : A 1 = 0
  abel : ∀ x, A (Real.exp x) = A x + 1
  deriv_pos : ∀ x, 0 < deriv A x

variable {A : ℝ → ℝ}

theorem IsCoordinate.differentiable (h : IsCoordinate A) : Differentiable ℝ A :=
  fun x => (h.analytic x).differentiableAt

theorem IsCoordinate.continuous (h : IsCoordinate A) : Continuous A :=
  h.differentiable.continuous

theorem IsCoordinate.zero_eq (h : IsCoordinate A) : A 0 = -1 := by
  have he := h.abel 0
  rw [Real.exp_zero, h.normalized] at he
  linarith

theorem IsCoordinate.strictMono (h : IsCoordinate A) : StrictMono A :=
  strictMono_of_deriv_pos h.deriv_pos

theorem IsCoordinate.range_eq (h : IsCoordinate A) : range A = Ioi (-2) := by
  apply Subset.antisymm
  · rintro _ ⟨x, rfl⟩
    have hy := h.strictMono (Real.exp_pos x)
    rw [h.zero_eq, h.abel] at hy
    change -2 < A x
    linarith
  · intro y hy
    have hbot : Tendsto A atBot (𝓝 (-2)) := by
      have ht := ((h.continuous.tendsto 0).comp Real.tendsto_exp_atBot).sub_const 1
      have he : (fun x => A (Real.exp x) - 1) = A := by funext x; simp [h.abel]
      change Tendsto (fun x => A (Real.exp x) - 1) atBot (𝓝 (A 0 - 1)) at ht
      rw [he,h.zero_eq] at ht
      norm_num at ht
      exact ht
    obtain ⟨x,hx⟩ := (hbot.eventually_lt_const hy).exists
    have hnat (n : ℕ) : ∃ z, A z = n := by
      induction n with
      | zero => exact ⟨1, by simp [h.normalized]⟩
      | succ n ih =>
        obtain ⟨z,hz⟩ := ih
        exact ⟨Real.exp z, by simp [h.abel, hz]⟩
    obtain ⟨n,hn⟩ := exists_nat_gt y
    obtain ⟨z,hz⟩ := hnat n
    exact intermediate_value_univ x z h.continuous ⟨hx.le, by linarith⟩

/-- Tetration on its natural interval, extended by zero elsewhere. -/
def tetration (A : ℝ → ℝ) (t : ℝ) : ℝ :=
  if -2 < t then Function.invFun A t else 0

theorem IsCoordinate.abel_tetration (h : IsCoordinate A) {t : ℝ} (ht : -2 < t) :
    A (tetration A t) = t := by
  rw [tetration, ite_eq_left ht]
  apply invFun_eq
  exact (show t ∈ range A by rw [h.range_eq]; exact ht)

theorem IsCoordinate.tetration_abel (h : IsCoordinate A) (x : ℝ) :
    tetration A (A x) = x := by
  have hx : A x ∈ Ioi (-2) := h.range_eq ▸ mem_range_self x
  exact h.strictMono.injective (h.abel_tetration hx)

theorem IsCoordinate.tetration_zero (h : IsCoordinate A) : tetration A 0 = 1 :=
  h.normalized ▸ h.tetration_abel 1

theorem IsCoordinate.tetration_add_one (h : IsCoordinate A) {t : ℝ} (ht : -2 < t) :
    tetration A (t + 1) = Real.exp (tetration A t) := by
  apply h.strictMono.injective
  rw [h.abel_tetration (by linarith), h.abel, h.abel_tetration ht]

theorem IsCoordinate.tetration_analytic (h : IsCoordinate A) {t : ℝ} (ht : -2 < t) :
    AnalyticAt ℝ (tetration A) t := by
  rw [← h.abel_tetration ht, ← analyticAt_comp_iff_of_deriv_ne_zero
    (h.analytic (tetration A t)) (h.deriv_pos _).ne']
  have he : tetration A ∘ A = id := funext h.tetration_abel
  rw [he]
  exact analyticAt_id

theorem IsCoordinate.tetration_deriv_pos (h : IsCoordinate A) {t : ℝ} (ht : -2 < t) :
    0 < deriv (tetration A) t := by
  have hh := (h.analytic (tetration A t)).differentiableAt.hasDerivAt.comp t
    (h.tetration_analytic ht).differentiableAt.hasDerivAt
  have he : id =ᶠ[𝓝 t] A ∘ tetration A := by
    filter_upwards [eventually_gt_nhds ht] with y hy
    exact (h.abel_tetration hy).symm
  have hu := (hh.congr_of_eventuallyEq he).unique (hasDerivAt_id t)
  nlinarith [h.deriv_pos (tetration A t)]

theorem IsCoordinate.tetration_strictMono (h : IsCoordinate A) :
    StrictMonoOn (tetration A) (Ioi (-2)) := by
  intro x hx y hy hxy
  apply h.strictMono.lt_iff_lt.mp
  rwa [h.abel_tetration hx, h.abel_tetration hy]

theorem IsCoordinate.graph (h : IsCoordinate A) :
    (fun t x => -2 < t ∧ tetration A t = x) = (fun t x => A x = t) := by
  funext t x
  apply propext
  constructor
  · rintro ⟨ht,rfl⟩
    exact h.abel_tetration ht
  · rintro rfl
    exact ⟨show A x ∈ Ioi (-2) by rw [← h.range_eq]; exact mem_range_self x,
      h.tetration_abel x⟩

end Short.RealAbel

namespace Short

/-- From real Abel existence and the analytic Abel o-minimality theorem. -/
theorem transexponential_of_abel (hom : AbelTheorem)
    (hex : ∃ A : ℝ → ℝ, (∀ x, AnalyticAt ℝ A x) ∧ A 1 = 0 ∧
      (∀ x, A (Real.exp x) = A x + 1) ∧ (∀ x, 0 < deriv A x)) :
    TransexponentialTheorem := by
  obtain ⟨A, han, hnorm, he, hd⟩ := hex
  let h : RealAbel.IsCoordinate A := ⟨han, hnorm, he, hd⟩
  have hr : ∀ t, -2 < t → RealAbel.tetration A (t + 1) =
      Real.exp (RealAbel.tetration A t) := fun _ ht => h.tetration_add_one ht
  refine ⟨RealAbel.tetration A, h.tetration_zero, hr,
    fun _ ht => ⟨h.tetration_analytic ht, h.tetration_deriv_pos ht⟩,
    ?_, tetration_transexponential hr, ?_⟩
  · intro t ht
    simp [RealAbel.tetration, not_lt_of_ge ht]
  · rw [TetrationOMinimal, h.graph]
    exact hom A han hd hnorm he

end Short
