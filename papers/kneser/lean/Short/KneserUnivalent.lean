import Short.KneserBoundary
import AbelFormalization.Basic

/-! Sufficient hypotheses on the Abel coordinate for the real application
of Trappmann–Kouznetsov, Theorem 5. In particular this result does not
assume that the translated half-open tiles parametrize the plane bijectively. -/

noncomputable section

namespace Short.Kneser
open Set Function Filter
open scoped Topology

/-- Only univalence on the initial half-open tile and at the real point
on its right edge is used. No global univalence or analytic continuation
across the entire seam is required. -/
structure IsUnivalentAbel (A : ℝ → ℝ) : Prop where
  analytic : ∀ x, AnalyticAt ℝ A x
  normalized : A 1 = 0
  abel : ∀ x, A (Real.exp x) = A x + 1
  complex : ∃ (a : ℝ) (F : ℂ → ℂ), 0 < a ∧ AnalyticOnNhd ℂ F (tile a) ∧
    InjOn F (insert (Real.exp a : ℂ) (tile a)) ∧ ∀ x : ℝ, F x = A x

variable {A : ℝ → ℝ}

theorem IsCoordinate.univalent (h : IsCoordinate A) : IsUnivalentAbel A := by
  obtain ⟨a,F,ha,H,hreal⟩ := h.complex
  refine ⟨h.analytic,h.normalized,h.abel,a,F,ha.pos,H.analytic,?_,hreal⟩
  have ha' : (a : ℂ) ∈ tile a := ha.mem_real ⟨le_rfl,by linarith [Real.add_one_le_exp a]⟩
  have heq : F (Real.exp a) = F a + 1 := by rw [hreal,hreal,h.abel,Complex.ofReal_add,Complex.ofReal_one]
  have hne {z : ℂ} (hz : z ∈ tile a) : F (Real.exp a) ≠ F z := by
    intro e
    have hh := (H.shift_inj ha' hz 1 0 (by simpa only [heq,Int.cast_one, Int.cast_zero,add_zero] using e)).2
    contradiction
  intro z hz w hw e
  rcases hz with rfl|hz <;> rcases hw with rfl|hw
  · rfl
  · exact (hne hw e).elim
  · exact (hne hz e.symm).elim
  · exact (H.shift_inj hz hw 0 0 (by simpa using e)).1

theorem IsUnivalentAbel.differentiable (h : IsUnivalentAbel A) : Differentiable ℝ A :=
  fun x => (h.analytic x).differentiableAt

theorem IsUnivalentAbel.continuous (h : IsUnivalentAbel A) : Continuous A :=
  h.differentiable.continuous

theorem IsUnivalentAbel.deriv_exp (h : IsUnivalentAbel A) (x : ℝ) :
    deriv A (Real.exp x) * Real.exp x = deriv A x := by
  have h₁ := (h.differentiable (Real.exp x)).hasDerivAt.comp x (Real.hasDerivAt_exp x)
  have e : A ∘ Real.exp = fun y => A y + 1 := funext h.abel
  rw [e] at h₁
  exact h₁.unique ((h.differentiable x).hasDerivAt.add_const 1)

theorem IsUnivalentAbel.deriv_ne_zero (h : IsUnivalentAbel A) (x : ℝ) : deriv A x ≠ 0 := by
  obtain ⟨a,F,ha,hF,hi,hreal⟩ := h.complex
  have hab : a < Real.exp a := by linarith [Real.add_one_le_exp a]
  have hmem (y : ℝ) (hy : y ∈ Ico a (Real.exp a)) : (y : ℂ) ∈ tile a := by
    simpa [tile, abs_of_nonneg (le_trans ha.le hy.1)] using hy
  have hmem' (y : ℝ) (hy : y ∈ Icc a (Real.exp a)) :
      (y : ℂ) ∈ insert (Real.exp a : ℂ) (tile a) := by
    rcases eq_or_lt_of_le hy.2 with rfl | hlt
    · exact mem_insert _ _
    · exact mem_insert_of_mem _ (hmem y ⟨hy.1,hlt⟩)
  have hmono : StrictMonoOn A (Icc a (Real.exp a)) := by
    refine ContinuousOn.strictMonoOn_of_injOn_Icc hab.le (by linarith [h.abel a])
      h.continuous.continuousOn ?_
    intro y hy z hz he
    exact Complex.ofReal_injective (hi (hmem' y hy) (hmem' z hz) (by rw [hreal,hreal,he]))
  apply real_induction (P := fun y => deriv A y ≠ 0) (a := a) _ _ x
  · intro y hy
    have hy' : y ∈ Icc a (Real.exp a) := ⟨hy.1,hy.2.le⟩
    have hz := hmem y hy
    let U := {z : ℂ | ‖z‖ < Real.exp a}
    have hU : U ∈ 𝓝 (y : ℂ) :=
      continuous_norm.continuousAt.eventually_lt continuousAt_const hz.2
    have hsmall : InjOn F (U ∩ {z | y ≤ z.re}) := by
      refine hi.mono ?_
      exact fun z h => mem_insert_of_mem _ ⟨hy.1.trans h.2,h.1⟩
    have hup : ∀ᶠ z : ℝ in 𝓝[>] y, (F y).re < (F z).re := by
      filter_upwards [(eventually_lt_nhds hy.2).filter_mono nhdsWithin_le_nhds,
        eventually_mem_nhdsWithin] with z hz hyz
      simp only [hreal,Complex.ofReal_re]
      exact hmono hy' ⟨hy.1.trans (show y < z from hyz).le,hz.le⟩ hyz
    have hlo : ∀ᶠ z : ℝ in 𝓝[<] y, (F z).re < (F y).re := by
      have hexp : ∀ᶠ z : ℝ in 𝓝 y, a < Real.exp z :=
        continuousAt_const.eventually_lt Real.continuous_exp.continuousAt
          (hab.trans_le (Real.exp_le_exp.mpr hy.1))
      filter_upwards [hexp.filter_mono nhdsWithin_le_nhds,
        eventually_mem_nhdsWithin] with z hz hzy
      simp only [hreal,Complex.ofReal_re]
      rcases le_or_gt a z with haz | hza
      · exact hmono ⟨haz,(show z < y from hzy).le.trans hy'.2⟩ hy' hzy
      have hexp' := Real.exp_lt_exp.mpr hza
      have hlt := hmono ⟨hz.le,hexp'.le⟩ ⟨hab.le,le_rfl⟩ hexp'
      rw [h.abel,h.abel] at hlt
      have hle := hmono.monotoneOn ⟨le_rfl,hab.le⟩ hy' hy.1
      linarith
    have hc := deriv_ne_zero_crossing (hF _ hz) hU hsmall (by simp [hreal]) hlo hup
    have h' := (hF y hz).differentiableAt.hasDerivAt.comp_ofReal
    have e : (fun x : ℝ => F x) = fun x : ℝ => (A x : ℂ) := funext hreal
    rw [e] at h'
    have he := h'.unique (h.differentiable y).hasDerivAt.ofReal_comp
    intro hbad
    apply hc
    simp [he, hbad]
  · intro y
    rw [← h.deriv_exp y,mul_ne_zero_iff]
    simp [Real.exp_ne_zero]

theorem IsUnivalentAbel.zero_eq (h : IsUnivalentAbel A) : A 0 = -1 := by
  have he := h.abel 0
  rw [Real.exp_zero, h.normalized] at he
  linarith

theorem IsUnivalentAbel.deriv_pos (h : IsUnivalentAbel A) (x : ℝ) : 0 < deriv A x := by
  have hc : Continuous (deriv A) :=
    continuous_iff_continuousAt.mpr fun y => (h.analytic y).deriv.continuousAt
  obtain ⟨c,_,hc'⟩ := exists_deriv_eq_slope A (show (0:ℝ) < 1 by norm_num)
    h.continuous.continuousOn h.differentiable.differentiableOn
  rw [h.zero_eq, h.normalized] at hc'
  by_contra hx
  obtain ⟨y,hy⟩ := intermediate_value_univ x c hc
    (show 0 ∈ Icc (deriv A x) (deriv A c) from ⟨le_of_not_gt hx, by rw [hc']; norm_num⟩)
  exact h.deriv_ne_zero y hy

theorem IsUnivalentAbel.strictMono (h : IsUnivalentAbel A) : StrictMono A :=
  strictMono_of_deriv_pos h.deriv_pos

theorem IsUnivalentAbel.range_eq (h : IsUnivalentAbel A) : range A = Ioi (-2) := by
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

theorem IsUnivalentAbel.isAbel (h : IsUnivalentAbel A) : AbelFormalization.IsAbel A :=
  ⟨fun x _ => h.analytic x,fun x _ => h.deriv_pos x,h.normalized,fun x _ => h.abel x⟩

theorem IsUnivalentAbel.abel_tetration (h : IsUnivalentAbel A) {t : ℝ} (ht : -2 < t) :
    A (tetration A t) = t := by
  rw [tetration, ite_eq_left ht]
  apply invFun_eq
  exact (show t ∈ range A by rw [h.range_eq]; exact ht)

theorem IsUnivalentAbel.tetration_abel (h : IsUnivalentAbel A) (x : ℝ) :
    tetration A (A x) = x := by
  have hx : A x ∈ Ioi (-2) := h.range_eq ▸ mem_range_self x
  exact h.strictMono.injective (h.abel_tetration hx)

theorem IsUnivalentAbel.tetration_zero (h : IsUnivalentAbel A) : tetration A 0 = 1 :=
  h.normalized ▸ h.tetration_abel 1

theorem IsUnivalentAbel.tetration_add_one (h : IsUnivalentAbel A) {t : ℝ} (ht : -2 < t) :
    tetration A (t + 1) = Real.exp (tetration A t) := by
  apply h.strictMono.injective
  rw [h.abel_tetration (by linarith), h.abel, h.abel_tetration ht]


theorem IsUnivalentAbel.tetration_analytic (h : IsUnivalentAbel A) {t : ℝ} (ht : -2 < t) :
    AnalyticAt ℝ (tetration A) t := by
  rw [← h.abel_tetration ht, ← analyticAt_comp_iff_of_deriv_ne_zero
    (h.analytic (tetration A t)) (h.deriv_ne_zero _)]
  have he : tetration A ∘ A = id := funext h.tetration_abel
  rw [he]
  exact analyticAt_id

theorem IsUnivalentAbel.tetration_deriv_pos (h : IsUnivalentAbel A) {t : ℝ} (ht : -2 < t) :
    0 < deriv (tetration A) t := by
  have hh := (h.analytic (tetration A t)).differentiableAt.hasDerivAt.comp t
    (h.tetration_analytic ht).differentiableAt.hasDerivAt
  have he : id =ᶠ[𝓝 t] A ∘ tetration A := by
    filter_upwards [eventually_gt_nhds ht] with y hy
    exact (h.abel_tetration hy).symm
  have hu := (hh.congr_of_eventuallyEq he).unique (hasDerivAt_id t)
  nlinarith [h.deriv_pos (tetration A t)]

end Short.Kneser
