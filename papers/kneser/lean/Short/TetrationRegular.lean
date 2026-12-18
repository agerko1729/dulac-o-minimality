import Short.KneserReal
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-! Propagation of analytic regularity from the real fundamental interval. -/
noncomputable section
open Set Function Filter
open scoped Topology
namespace Short.RealTetration

def Good (T : ℝ → ℝ) (x : ℝ) : Prop :=
  AnalyticAt ℝ T x ∧ 0 < deriv T x

variable {T : ℝ → ℝ} (he : ∀ t, -2 < t → T (t+1) = Real.exp (T t))
include he

theorem step {t : ℝ} (ht : -2 < t) : Good T (t+1) ↔ Good T t := by
  let S : ℝ → ℝ := fun x => x + 1
  have hs : AnalyticAt ℝ S t := analyticAt_id.add analyticAt_const
  have hd : HasDerivAt S 1 t := (hasDerivAt_id t).add_const 1
  have hm : T ∘ S =ᶠ[𝓝 t] Real.exp ∘ T := by
    filter_upwards [eventually_gt_nhds ht] with u hu
    exact he u hu
  have heq : AnalyticAt ℝ T (t+1) ↔ AnalyticAt ℝ T t := by
    constructor
    · intro ha
      have hp : 0 < T (t+1) := by rw [he t ht]; exact Real.exp_pos _
      change AnalyticAt ℝ T (S t) at ha
      change 0 < (T ∘ S) t at hp
      have hl : AnalyticAt ℝ (Real.log ∘ (T ∘ S)) t :=
        (analyticAt_log hp).comp (ha.comp hs)
      apply hl.congr
      filter_upwards [eventually_gt_nhds ht] with u hu
      simp [S, he u hu]
    · intro ha
      apply (analyticAt_comp_iff_of_deriv_ne_zero hs (by rw [hd.deriv]; norm_num)).mp
      exact (analyticAt_rexp.comp ha).congr hm.symm
  have hderiv (ha : AnalyticAt ℝ T (t+1)) (hb : AnalyticAt ℝ T t) :
      deriv T (t+1) = Real.exp (T t) * deriv T t := by
    have h1 := ha.differentiableAt.hasDerivAt.comp t hd
    have h2 := (Real.hasDerivAt_exp (T t)).comp t hb.differentiableAt.hasDerivAt
    simpa using h1.unique (h2.congr_of_eventuallyEq hm)
  constructor
  · rintro ⟨ha,hp⟩
    refine ⟨heq.mp ha, ?_⟩
    rw [hderiv ha (heq.mp ha)] at hp
    exact (mul_pos_iff_of_pos_left (Real.exp_pos _)).mp hp
  · rintro ⟨ha,hp⟩
    exact ⟨heq.mpr ha, by rw [hderiv (heq.mpr ha) ha]; exact mul_pos (Real.exp_pos _) hp⟩

theorem extend (hb : ∀ x ∈ Icc (0 : ℝ) 1, Good T x) (t : ℝ) (ht : -2 < t) :
    Good T t := by
  have hu (n : ℕ) : ∀ x : ℝ, 0 ≤ x → x ≤ n → Good T x := by
    induction n with
    | zero => intro x hx hx'; exact hb x ⟨hx, hx'.trans (by norm_num)⟩
    | succ n ih =>
      intro x hx hx'
      by_cases h : x ≤ 1
      · exact hb x ⟨hx,h⟩
      push_cast at hx'
      simpa using (step he (t := x-1) (by linarith)).mpr (ih _ (by linarith) (by linarith))
  obtain ⟨n,hn⟩ := exists_nat_gt (t+1+1)
  exact (step he ht).mp ((step he (by linarith)).mp (hu _ _ (by linarith) hn.le))

end Short.RealTetration
