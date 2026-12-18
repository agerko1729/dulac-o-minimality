import Short.GraphStatement
import Short.TetrationRegular

/-! Invert a real tetration on its natural domain -/
noncomputable section
open Set Function Filter
open scoped Topology
namespace Short.RealTetration

variable {T : ℝ → ℝ} (hn : T 0 = 1) (he : ∀ t, -2 < t → T (t+1) = Real.exp (T t))
  (hg : ∀ t, -2 < t → Good T t)

include hg in
theorem strict : StrictMonoOn T (Ioi (-2)) :=
  strictMonoOn_of_deriv_pos (convex_Ioi _)
    (fun t ht => (hg t ht).1.continuousAt.continuousWithinAt)
    (fun t ht => (hg t (interior_subset ht)).2)

include hn he hg in
theorem onto (x : ℝ) : ∃ t, -2 < t ∧ T t = x := by
  have h1 : T 1 = Real.exp 1 := by simpa [hn] using he 0 (by norm_num)
  have hm : T (-1) = 0 := by
    have hh := he (-1) (by norm_num)
    apply Real.exp_injective
    simpa [hn] using hh.symm
  apply Kneser.real_induction (P := fun y => ∃ t, -2 < t ∧ T t = y) (a := 1) _ _ x
  · intro y hy
    have hc : ContinuousOn T (Icc 0 1) := fun t ht =>
      (hg t (by linarith [ht.1])).1.continuousAt.continuousWithinAt
    obtain ⟨t,ht,heq⟩ := intermediate_value_Icc zero_le_one hc
      (show y ∈ Icc (T 0) (T 1) by rw [hn,h1]; exact ⟨hy.1,hy.2.le⟩)
    exact ⟨t,by linarith [ht.1],heq⟩
  · intro y
    constructor
    · rintro ⟨t,ht,heq⟩
      have hp : -1 < t := by
        by_contra! hbad
        have h := (strict hg).monotoneOn ht (by norm_num : (-1:ℝ) ∈ Ioi (-2)) hbad
        rw [heq, hm] at h
        exact (not_le.mpr (Real.exp_pos y)) h
      refine ⟨t-1,by linarith,Real.exp_injective ?_⟩
      rw [← he _ (by linarith), sub_add_cancel, heq]
    · rintro ⟨t,ht,heq⟩
      exact ⟨t+1,by linarith,by rw [he t ht, heq]⟩

theorem reduction (h : AbelTheorem) : RealTetrationTheorem := by
  intro T hn he hb
  have hg := extend he hb
  choose A hD hleft using onto hn he hg
  have hr (t : ℝ) (ht : -2 < t) : A (T t) = t :=
    (strict hg).injOn (hD _) ht (hleft _)
  have hrloc (x : ℝ) : id =ᶠ[𝓝 (A x)] A ∘ T := by
    filter_upwards [eventually_gt_nhds (hD x)] with y hy
    exact (hr y hy).symm
  have ha (x : ℝ) : AnalyticAt ℝ A x := by
    rw [← hleft x, ← analyticAt_comp_iff_of_deriv_ne_zero (hg _ (hD x)).1 (hg _ (hD x)).2.ne']
    exact analyticAt_id.congr (hrloc x)
  have hp (x : ℝ) : 0 < deriv A x := by
    have hd := (ha (T (A x))).differentiableAt.hasDerivAt.comp (A x)
      (hg _ (hD x)).1.differentiableAt.hasDerivAt
    have hu := (hd.congr_of_eventuallyEq (hrloc x)).unique (hasDerivAt_id (A x))
    rw [hleft] at hu
    nlinarith [(hg _ (hD x)).2]
  have hn' : A 1 = 0 := by rw [← hn, hr 0 (by norm_num)]
  have he' (x : ℝ) : A (Real.exp x) = A x + 1 := by
    have heq : T (A x + 1) = Real.exp x := by rw [he _ (hD x), hleft]
    rw [← heq, hr _ (by linarith [hD x])]
  have hext : (fun t x => -2 < t ∧ T t = x) = (fun t x => A x = t) := by
    funext t x
    apply propext
    constructor
    · rintro ⟨ht,rfl⟩
      exact hr t ht
    · rintro rfl
      exact ⟨hD x,hleft x⟩
  rw [TetrationOMinimal, hext]
  exact h A ha hp hn' he'

end Short.RealTetration
