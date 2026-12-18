import Short.KneserTile
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.SpecialFunctions.Exp

/-! Real consequences of Kneser's normalized complex fundamental
domain data. We do not postulate the existence of these data. -/

noncomputable section

namespace Short.Kneser

open Set Function Filter
open scoped Topology

/-- Complex characterization of a normalized real coordinate.
The complex extension is needed only on the fundamental region,
locally along its seam, and on the real axis. -/
structure IsCoordinate (A : ℝ → ℝ) : Prop where
  analytic : ∀ x, AnalyticAt ℝ A x
  normalized : A 1 = 0
  abel : ∀ x, A (Real.exp x) = A x + 1
  complex : ∃ (a : ℝ) (F : ℂ → ℂ), FirstFixedPoint a ∧ Tiling a F ∧
    ∀ x : ℝ, F x = A x

/-- Iteration of exp and log transports any invariant predicate from
the half-open fundamental interval to the whole real line. -/
theorem real_induction {P : ℝ → Prop} {a : ℝ}
    (hbase : ∀ x ∈ Ico a (Real.exp a), P x)
    (hstep : ∀ x, P (Real.exp x) ↔ P x) (x : ℝ) : P x := by
  have hup (n : ℕ) : ∀ y : ℝ, a ≤ y → y < a + n → P y := by
    induction n with
    | zero =>
      intro y hy hy'
      simp at hy'
      exact (not_lt_of_ge hy hy').elim
    | succ n ih =>
      intro y hy hy'
      by_cases h : y < Real.exp a
      · exact hbase y ⟨hy,h⟩
      have he : Real.exp a ≤ y := le_of_not_gt h
      have hy0 : 0 < y := (Real.exp_pos a).trans_le he
      rw [← Real.exp_log hy0, hstep]
      apply ih (Real.log y)
      · exact (Real.le_log_iff_exp_le hy0).mpr he
      · have hh := Real.add_one_le_exp (Real.log y)
        rw [Real.exp_log hy0] at hh
        push_cast at hy'
        linarith
  have hi (y : ℝ) (hy : a ≤ y) : P y := by
    obtain ⟨n, hn⟩ := exists_nat_gt (y - a)
    exact hup n y hy (by linarith)
  have hdn (n : ℕ) : ∀ y : ℝ, a ≤ y + n → P y := by
    induction n with
    | zero => simpa using hi
    | succ n ih =>
      intro y hy
      apply (hstep y).mp
      apply ih
      push_cast at hy
      linarith [Real.add_one_le_exp y]
  obtain ⟨n, hn⟩ := exists_nat_gt (a - x)
  exact hdn n x (by linarith)

variable {A : ℝ → ℝ}

theorem IsCoordinate.differentiable (h : IsCoordinate A) : Differentiable ℝ A :=
  fun x => (h.analytic x).differentiableAt

theorem IsCoordinate.continuous (h : IsCoordinate A) : Continuous A :=
  h.differentiable.continuous

theorem IsCoordinate.deriv_exp (h : IsCoordinate A) (x : ℝ) :
    deriv A (Real.exp x) * Real.exp x = deriv A x := by
  have h₁ := (h.differentiable (Real.exp x)).hasDerivAt.comp x (Real.hasDerivAt_exp x)
  have e : A ∘ Real.exp = fun y => A y + 1 := funext h.abel
  rw [e] at h₁
  exact h₁.unique ((h.differentiable x).hasDerivAt.add_const 1)

theorem IsCoordinate.deriv_ne_zero (h : IsCoordinate A) (x : ℝ) : deriv A x ≠ 0 := by
  obtain ⟨a,F,ha,hF,hreal⟩ := h.complex
  apply real_induction (P := fun y => deriv A y ≠ 0) (a := a) _ _ x
  · intro y hy
    have hz := ha.mem_real hy
    have h' := (hF.analytic y hz).differentiableAt.hasDerivAt.comp_ofReal
    have e : (fun x : ℝ => F x) = fun x : ℝ => (A x : ℂ) := funext hreal
    rw [e] at h'
    have he := h'.unique (h.differentiable y).hasDerivAt.ofReal_comp
    intro hbad
    apply hF.deriv_ne_zero ha hz
    simp [he, hbad]
  · intro y
    rw [← h.deriv_exp y, mul_ne_zero_iff]
    simp [Real.exp_ne_zero]

theorem IsCoordinate.zero_eq (h : IsCoordinate A) : A 0 = -1 := by
  have he := h.abel 0
  rw [Real.exp_zero, h.normalized] at he
  linarith

theorem IsCoordinate.deriv_pos (h : IsCoordinate A) (x : ℝ) : 0 < deriv A x := by
  have hc : Continuous (deriv A) :=
    continuous_iff_continuousAt.mpr fun y => (h.analytic y).deriv.continuousAt
  obtain ⟨c,_,hc'⟩ := exists_deriv_eq_slope A (show (0:ℝ) < 1 by norm_num)
    h.continuous.continuousOn h.differentiable.differentiableOn
  rw [h.zero_eq, h.normalized] at hc'
  by_contra hx
  obtain ⟨y,hy⟩ := intermediate_value_univ x c hc
    (show 0 ∈ Icc (deriv A x) (deriv A c) from ⟨le_of_not_gt hx, by rw [hc']; norm_num⟩)
  exact h.deriv_ne_zero y hy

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
    (h.analytic (tetration A t)) (h.deriv_ne_zero _)]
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

end Short.Kneser
