-- Contour differentiation adapted from Chernikov, acf1a5a (Apache 2.0).
import AbelFormalization.AnalyticCircleParameter
import Short.SeedKernel

/-! Holomorphic integration with a continuous angular weight.  The
kernel need only be analytic where the weight is supported. -/

noncomputable section
namespace Short.Seed
open Set Filter Metric Complex AbelFormalization
open scoped Topology Interval
set_option autoImplicit false

def mean (f : ℂ → ℂ) : ℂ :=
  (2 * Real.pi * I)⁻¹ • ∮ u in C(0,1/1000), f u

structure Weight (S : Set ℂ) (a : ℂ → ℂ) : Prop where
  closed : IsClosed S
  cont : Continuous a
  off : ∀ u, u ∉ S → a u = 0
  bound : ∀ u, ‖a u‖ ≤ 1

variable {U S : Set ℂ} {a : ℂ → ℂ} {F : ℂ × ℂ → ℂ}

theorem Weight.continuous {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (ha : Weight S a) {G : ℂ × ℂ → E}
    (hg : ∀ p ∈ U ×ˢ (sphere (0:ℂ) (1/1000) ∩ S), ContinuousAt G p) :
    ContinuousOn (fun p : ℂ × ℂ ↦ a p.2 • G p) (U ×ˢ sphere (0:ℂ) (1/1000)) := by
  intro p hp
  by_cases h : p.2 ∈ S
  · exact ((ha.cont.comp continuous_snd).continuousAt.smul
      (hg p ⟨hp.1, hp.2, h⟩)).continuousWithinAt
  · have he : (fun p : ℂ × ℂ ↦ a p.2 • G p) =ᶠ[𝓝 p] (fun _ ↦ 0) := by
      filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
        (ha.closed.isOpen_compl.mem_nhds h)] with q hq
      rw [ha.off q.2 hq, zero_smul]
    exact (continuousAt_const.congr_of_eventuallyEq he).continuousWithinAt

theorem Weight.integrable (ha : Weight S a)
    (hF : AnalyticOnNhd ℂ F (U ×ˢ (sphere (0:ℂ) (1/1000) ∩ S)))
    {z : ℂ} (hz : z ∈ U) :
    CircleIntegrable (fun u ↦ a u * F (z,u)) 0 (1/1000) := by
  apply ContinuousOn.circleIntegrable (by norm_num)
  exact (ha.continuous (fun p hp ↦ (hF p hp).continuousAt)).comp
    (continuous_const.prodMk continuous_id).continuousOn (fun u hu ↦ ⟨hz,hu⟩)

theorem Weight.analytic (ha : Weight S a) (hU : IsOpen U)
    (hF : AnalyticOnNhd ℂ F (U ×ˢ (sphere (0:ℂ) (1/1000) ∩ S))) :
    AnalyticOnNhd ℂ (fun z ↦ mean (fun u ↦ a u * F (z,u))) U := by
  let Ψ : ℂ × ℝ → ℂ × ℂ := fun v ↦ (v.1, circleMap 0 (1/1000) v.2)
  have hΨ : Continuous Ψ := continuous_fst.prodMk
    ((continuous_circleMap 0 (1/1000)).comp continuous_snd)
  have hm : MapsTo Ψ (U ×ˢ uIcc 0 (2 * Real.pi)) (U ×ˢ sphere (0 : ℂ) (1/1000)) :=
    fun v hv ↦ ⟨hv.1, circleMap_mem_sphere 0 (by norm_num) _⟩
  let W : ℂ × ℝ → ℂ := fun v ↦ deriv (circleMap 0 (1/1000)) v.2
  have hW : Continuous W := by
    simp only [W, deriv_circleMap]
    fun_prop
  let D : ℂ × ℂ → ℂ →L[ℂ] ℂ := fun p ↦ circleParameterDerivative F p.1 p.2
  have hD : ∀ p ∈ U ×ˢ (sphere (0:ℂ) (1/1000) ∩ S), ContinuousAt D p :=
    fun p hp ↦ (hF.fderiv p hp).continuousAt.clm_comp continuousAt_const
  apply DifferentiableOn.analyticOnNhd _ hU
  intro z hz
  have hh := hasFDerivAt_intervalIntegral_of_continuousOn
    (F := fun v ↦ W v • a (Ψ v).2 • F (Ψ v))
    (D := fun v ↦ W v • a (Ψ v).2 • D (Ψ v)) hU
    (hW.continuousOn.smul ((ha.continuous (fun p hp ↦ (hF p hp).continuousAt)).comp
      hΨ.continuousOn hm))
    (hW.continuousOn.smul ((ha.continuous hD).comp hΨ.continuousOn hm))
    (by
      intro q hq t ht
      let v := circleMap 0 (1/1000) t
      let w := deriv (circleMap 0 (1/1000)) t
      change HasFDerivAt (fun y ↦ w • a v • F (y,v)) (w • a v • D (q,v)) q
      by_cases h : v ∈ S
      · have hf := hF (q,v) ⟨hq,circleMap_mem_sphere 0 (by norm_num) t,h⟩
        exact ((hf.differentiableAt.hasFDerivAt.comp q
            (hasFDerivAt_prodMk_left (𝕜 := ℂ) q v)).const_smul (a v)).const_smul w
      · have h0 : w • a v • D (q,v) = 0 := by ext; simp [ha.off v h]
        rw [h0]
        simp only [ha.off v h, zero_smul, smul_zero]
        exact hasFDerivAt_const _ _) hz
  exact (hh.differentiableAt.const_smul ((2 * Real.pi * I)⁻¹)).differentiableWithinAt

end Short.Seed

/-! The two weighted pieces of a Cauchy operator. -/

noncomputable section
namespace Short.Seed
open Set Filter Metric Complex
open scoped Topology
set_option autoImplicit false

def clip (u : ℂ) : ℝ := max 0 (min 1 (1/2 + 2000*u.re))
def a (u : ℂ) : ℂ := clip u
def b (u : ℂ) : ℂ := 1-a u

theorem clip_bounds (u : ℂ) : 0 ≤ clip u ∧ clip u ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem a_weight : Weight right a where
  closed := isClosed_le continuous_const continuous_re
  cont := by unfold a clip; fun_prop
  off := by
    intro u hu
    change ¬ -(1/4000) ≤ u.re at hu
    have h : 1/2 + 2000*u.re ≤ 0 := by linarith
    simp only [a, clip, max_eq_left ((min_le_right 1 _).trans h), ofReal_zero]
  bound := by
    intro u
    simp only [a, norm_real, Real.norm_eq_abs, abs_of_nonneg (clip_bounds u).1]
    exact (clip_bounds u).2

theorem b_weight : Weight left b where
  closed := isClosed_le continuous_re continuous_const
  cont := continuous_const.sub a_weight.cont
  off := by
    intro u hu
    change ¬ u.re ≤ 1/4000 at hu
    have h : 1 ≤ 1/2 + 2000*u.re := by linarith
    rw [b, a, clip, min_eq_left h, max_eq_right zero_le_one, ofReal_one, sub_self]
  bound := by
    intro u
    have h := clip_bounds u
    rw [b, a, ← ofReal_one, ← ofReal_sub, norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith

def term (F G : ℂ × ℂ → ℂ) (h : ℂ → ℂ) (z u : ℂ) : ℂ :=
  a u * (h u * F (z,u)) + b u * (h u * G (z,u))

def op (F G : ℂ × ℂ → ℂ) (h : ℂ → ℂ) (z : ℂ) : ℂ := mean (term F G h z)

structure Bounds (U : Set ℂ) (F G : ℂ × ℂ → ℂ) (C : ℝ) : Prop where
  ho : IsOpen U
  nonneg : 0 ≤ C
  ran : AnalyticOnNhd ℂ F (U ×ˢ (circle ∩ right))
  lan : AnalyticOnNhd ℂ G (U ×ˢ (circle ∩ left))
  rb : ∀ z ∈ U, ∀ u ∈ circle ∩ right, ‖F (z,u)‖ ≤ C
  lb : ∀ z ∈ U, ∀ u ∈ circle ∩ left, ‖G (z,u)‖ ≤ C

variable {U S : Set ℂ} {C M : ℝ} {F G : ℂ × ℂ → ℂ} {h : ℂ → ℂ}

theorem mul_analytic (hh : AnalyticOnNhd ℂ h disc)
    (hF : AnalyticOnNhd ℂ F (U ×ˢ (circle ∩ S))) :
    AnalyticOnNhd ℂ (fun p ↦ h p.2 * F p) (U ×ˢ (circle ∩ S)) :=
  fun p hp ↦ ((hh p.2 (circle_disc hp.2.1)).comp analyticAt_snd).mul (hF p hp)

theorem Bounds.integrable (hb : Bounds U F G C) (hh : AnalyticOnNhd ℂ h disc)
    {z : ℂ} (hz : z ∈ U) : CircleIntegrable (term F G h z) 0 (1/1000) :=
  (a_weight.integrable (mul_analytic hh hb.ran) hz).add
    (b_weight.integrable (mul_analytic hh hb.lan) hz)

theorem mean_add {f g : ℂ → ℂ}
    (hf : CircleIntegrable f 0 (1/1000)) (hg : CircleIntegrable g 0 (1/1000)) :
    mean (fun u ↦ f u + g u) = mean f + mean g := by
  unfold mean
  rw [circleIntegral.integral_add hf hg, smul_add]

theorem mean_sub {f g : ℂ → ℂ}
    (hf : CircleIntegrable f 0 (1/1000)) (hg : CircleIntegrable g 0 (1/1000)) :
    mean (fun u ↦ f u - g u) = mean f - mean g := by
  unfold mean
  rw [circleIntegral.integral_sub hf hg, smul_sub]

theorem Bounds.analytic (hb : Bounds U F G C) (hh : AnalyticOnNhd ℂ h disc) :
    AnalyticOnNhd ℂ (op F G h) U := by
  intro z hz
  have h₁ := a_weight.analytic hb.ho (mul_analytic hh hb.ran) z hz
  have h₂ := b_weight.analytic hb.ho (mul_analytic hh hb.lan) z hz
  apply (h₁.add h₂).congr
  filter_upwards [hb.ho.mem_nhds hz] with w hw
  exact (mean_add (a_weight.integrable (mul_analytic hh hb.ran) hw)
    (b_weight.integrable (mul_analytic hh hb.lan) hw)).symm

theorem Weight.term_bound {v : ℂ → ℂ} (hv : Weight S v) (hc : 0 ≤ C)
    {z u : ℂ} (hu : u ∈ circle)
    (hh : ‖h u‖ ≤ M) (hF : ∀ q ∈ circle ∩ S, ‖F (z,q)‖ ≤ C) :
    ‖v u * (h u * F (z,u))‖ ≤ M*C := by
  have hm := (norm_nonneg _).trans hh
  by_cases he : u ∈ S
  · rw [norm_mul, norm_mul]
    exact (mul_le_of_le_one_left (by positivity) (hv.bound u)).trans
      (mul_le_mul hh (hF u ⟨hu,he⟩) (norm_nonneg _) hm)
  · rw [hv.off u he, zero_mul, norm_zero]
    exact mul_nonneg hm hc

theorem Bounds.op_bound (hb : Bounds U F G C) (hh : ∀ u ∈ circle, ‖h u‖ ≤ M)
    {z : ℂ} (hz : z ∈ U) : ‖op F G h z‖ ≤ (1/1000) * (M*C + M*C) := by
  apply circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const (by norm_num)
  intro u hu
  exact (norm_add_le _ _).trans (add_le_add
    (a_weight.term_bound hb.nonneg hu (hh u hu) (hb.rb z hz))
    (b_weight.term_bound hb.nonneg hu (hh u hu) (hb.lb z hz)))

end Short.Seed

/-! The lift inverts the germ difference `f(exp w) - f(w)` up to
an error of operator norm less than one on the seam circle. -/

noncomputable section
namespace Short.Seed
open Set Filter Metric Complex
open scoped Topology
set_option autoImplicit false

def pr (p : ℂ × ℂ) : ℂ := exp p.2 / (exp p.2 - p.1)
def pl (p : ℂ × ℂ) : ℂ := -(p.2-p.1)⁻¹
def br (p : ℂ × ℂ) : ℂ := H (p.2-p.1) - pr p
def bl (p : ℂ × ℂ) : ℂ := (exp p.1 - p.2)⁻¹

theorem small_diff {u z : ℂ} (hu : u ∈ circle) (hz : z ∈ disc) : ‖u-z‖ ≤ 1/2 := by
  linarith [norm_sub_le u z, circle_norm hu, disc_norm hz]

theorem pr_analytic {p : ℂ × ℂ} (h : 0 < ‖exp p.2 - p.1‖) :
    AnalyticAt ℂ pr p :=
  analyticAt_snd.cexp'.div (analyticAt_snd.cexp'.sub analyticAt_fst) (norm_pos_iff.mp h)

theorem lift_bounds : Bounds tube pr pl 10000 where
  ho := open_tube
  nonneg := by norm_num
  ran := fun p hp ↦ pr_analytic (by linarith [away_right hp.1 hp.2])
  lan := by
    intro p hp
    have he := away_left hp.1 hp.2
    have hn : p.2 - p.1 ≠ 0 := norm_pos_iff.mp (by linarith)
    exact ((analyticAt_snd.sub analyticAt_fst).inv hn).neg
  rb := by
    intro z hz u hu
    have he := away_right hz hu
    change ‖exp u / (exp u-z)‖ ≤ 10000
    rw [norm_div, div_le_iff₀ (by linarith : 0 < ‖exp u-z‖)]
    linarith [exp_bound hu.1]
  lb := by
    intro z hz u hu
    have he := away_left hz hu
    change ‖-(u-z)⁻¹‖ ≤ 10000
    rw [norm_neg, norm_inv, ← one_div, div_le_iff₀ (by linarith : 0 < ‖u-z‖)]
    linarith

theorem error_bounds : Bounds disc br bl 10 where
  ho := isOpen_ball
  nonneg := by norm_num
  ran := by
    intro p hp
    have ht := away_disc (circle_disc hp.2.1) hp.1
    have hh := H_analytic (small_diff hp.2.1 hp.1)
    have hh' : AnalyticAt ℂ (fun q : ℂ × ℂ ↦ H (q.2 - q.1)) p :=
      hh.comp (f := fun q : ℂ × ℂ ↦ q.2 - q.1) (analyticAt_snd.sub analyticAt_fst)
    exact hh'.sub (pr_analytic (by linarith))
  lan := by
    intro p hp
    have ht := away_disc hp.1 (circle_disc hp.2.1)
    have hn : exp p.1 - p.2 ≠ 0 := norm_pos_iff.mp (by linarith)
    exact (analyticAt_fst.cexp'.sub analyticAt_snd).inv hn
  rb := by
    intro z hz u hu
    have he := away_disc (circle_disc hu.1) hz
    have hp : ‖pr (z,u)‖ ≤ 4 := by
      change ‖exp u / (exp u-z)‖ ≤ 4
      rw [norm_div, div_le_iff₀ (by linarith : 0 < ‖exp u-z‖)]
      linarith [exp_bound hu.1]
    change ‖H (u-z) - pr (z,u)‖ ≤ 10
    linarith [norm_sub_le (H (u-z)) (pr (z,u)), H_bound (small_diff hu.1 hz)]
  lb := by
    intro z hz u hu
    have he := away_disc hz (circle_disc hu.1)
    change ‖(exp z-u)⁻¹‖ ≤ 10
    rw [norm_inv, ← one_div, div_le_iff₀ (by linarith : 0 < ‖exp z-u‖)]
    linarith

theorem kernel_identity (h : ℂ → ℂ) {w u : ℂ}
    (hw : w ∈ ball (0 : ℂ) (1/1000)) (hu : u ∈ circle) :
    term pr pl h (exp w) u - term pr pl h w u - term br bl h w u = (u-w)⁻¹ * h u := by
  have hn : u ≠ w := sphere_disjoint_ball.ne_of_mem hu hw
  have he := H_eq hn (small_diff hu (small_disc (ball_subset_closedBall hw)))
  unfold term br bl pr pl b
  dsimp only
  rw [← he, show u-exp w = -(exp w-u) by ring, inv_neg]
  ring

theorem lift_identity {h : ℂ → ℂ} (hh : AnalyticOnNhd ℂ h disc)
    {w : ℂ} (hw : w ∈ ball (0 : ℂ) (1/1000)) (h₀ : w ∈ tube) (h₁ : exp w ∈ tube) :
    op pr pl h (exp w) - op pr pl h w - op br bl h w = h w := by
  have hp := lift_bounds.integrable hh h₁
  have hq := lift_bounds.integrable hh h₀
  have hb := error_bounds.integrable hh (small_disc (ball_subset_closedBall hw))
  unfold op
  have hdiff : CircleIntegrable
      (fun u ↦ term pr pl h (exp w) u - term pr pl h w u) 0 (1/1000) := hp.sub hq
  rw [← mean_sub hp hq, ← mean_sub hdiff hb]
  unfold mean
  have he := circleIntegral.integral_congr (by norm_num : (0:ℝ) ≤ 1/1000)
    (c := 0) (fun u hu ↦ kernel_identity h hw hu)
  rw [he]
  have hd := hh.differentiableOn.mono (closure_ball_subset_closedBall.trans small_disc)
  exact hd.diffContOnCl.two_pi_i_inv_smul_circleIntegral_sub_inv_smul hw

end Short.Seed
