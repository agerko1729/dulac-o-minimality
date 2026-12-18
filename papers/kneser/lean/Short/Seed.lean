import Short.SeedContour
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Complex.RealDeriv

/-!
# Existence of an analytic Abel coordinate for the ordinary exponential

Write `D f(w) = f(exp w) - f(w)`. For holomorphic data on a small
disc about zero, the two contour operators `P = op pr pl` and
`B = op br bl` satisfy `D P h = h + B h` as germs at zero. On the
integration circle the norm of `B` is at most `1/50`.

Starting with the defect `1 + w - exp w` of the identity function,
iterate `-B`. Applying `P` and summing gives a holomorphic correction
on a tube around the real segment `[0,1]`. The norm of its derivative
is strictly less than one along the segment by Cauchy's estimate. Adding the real
part of the correction to the identity gives a real analytic seed with
positive derivative and compatible endpoint germs. Its Abel translations
give the global coordinate of `Short.exists_analytic_abel`.
-/

noncomputable section
namespace Short.Seed
open Set Filter Metric Complex
open scoped Topology
set_option autoImplicit false

def residual : ℕ → ℂ → ℂ
  | 0, w => 1+w-exp w
  | n+1, w => -op br bl (residual n) w

def lift (n : ℕ) : ℂ → ℂ := op pr pl (residual n)
def correction (z : ℂ) : ℂ := ∑' n : ℕ, lift n z

theorem residual_an (n : ℕ) : AnalyticOnNhd ℂ (residual n) disc := by
  induction n with
  | zero => exact (analyticOnNhd_const.add analyticOnNhd_id).sub analyticOnNhd_cexp
  | succ n ih => exact (error_bounds.analytic ih).neg

def size (n : ℕ) : ℝ := (1/1000000) * (1/2)^n

theorem size_nonneg (n : ℕ) : 0 ≤ size n := by unfold size; positivity
theorem size_succ (n : ℕ) : size (n+1) = size n / 2 := by unfold size; rw [pow_succ]; ring

theorem size_sum : Summable size := summable_geometric_two.mul_left _

theorem residual_bound (n : ℕ) (u : ℂ) (hu : u ∈ closedBall (0:ℂ) (1/1000)) :
    ‖residual n u‖ ≤ size n := by
  induction n generalizing u with
  | zero =>
    have h := mem_closedBall_zero_iff.mp hu
    have he := norm_exp_sub_one_sub_id_le (x := u) (by linarith)
    rw [residual, show 1+u-exp u = -(exp u-1-u) by ring, norm_neg]
    simp only [size, pow_zero, mul_one]
    nlinarith [norm_nonneg u]
  | succ n ih =>
    have hb := error_bounds.op_bound (fun v hv ↦ ih v (sphere_subset_closedBall hv))
      (small_disc hu)
    rw [residual, norm_neg, size_succ]
    linarith [size_nonneg n]

theorem lift_an (n : ℕ) : AnalyticOnNhd ℂ (lift n) tube :=
  lift_bounds.analytic (residual_an n)

theorem lift_bound (n : ℕ) (z : ℂ) (hz : z ∈ tube) : ‖lift n z‖ ≤ 20 * size n := by
  have hb := lift_bounds.op_bound
    (fun u hu ↦ residual_bound n u (sphere_subset_closedBall hu)) hz
  unfold lift
  linarith

theorem lift_sum {z : ℂ} (hz : z ∈ tube) : Summable (fun n ↦ lift n z) :=
  (size_sum.mul_left 20).of_norm_bounded (fun n ↦ lift_bound n z hz)

theorem correction_an : AnalyticOnNhd ℂ correction tube :=
  (differentiableOn_tsum_of_summable_norm (size_sum.mul_left 20)
    (fun n ↦ (lift_an n).differentiableOn) open_tube lift_bound).analyticOnNhd open_tube

theorem correction_bound {z : ℂ} (hz : z ∈ tube) : ‖correction z‖ ≤ 1/25000 := by
  have hn := (lift_sum hz).norm
  calc
    ‖correction z‖ ≤ ∑' n, ‖lift n z‖ := norm_tsum_le_tsum_norm hn
    _ ≤ ∑' n, 20 * size n := hn.tsum_le_tsum (fun n ↦ lift_bound n z hz) (size_sum.mul_left 20)
    _ = 1/25000 := by
      rw [tsum_mul_left]
      unfold size
      rw [tsum_mul_left, tsum_geometric_two]
      norm_num

theorem correction_deriv {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    ‖deriv correction (x : ℂ)‖ < 1 := by
  have hs : closedBall (x : ℂ) (1/20000) ⊆ tube :=
    (closedBall_subset_ball (by norm_num : (1:ℝ)/20000 < 1/10000)).trans (ball_tube hx)
  have hd := correction_an.differentiableOn.mono (closure_ball_subset_closedBall.trans hs)
  exact (norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num) hd.diffContOnCl
    (fun z hz ↦ correction_bound (hs (sphere_subset_closedBall hz)))).trans_lt (by norm_num)

theorem correction_identity {w : ℂ} (hw : w ∈ ball (0 : ℂ) (1/1000))
    (h₀ : w ∈ tube) (h₁ : exp w ∈ tube) :
    correction (exp w) - correction w = 1 + w - exp w := by
  have hs : Summable (fun n ↦ residual n w) :=
    size_sum.of_norm_bounded (fun n ↦ residual_bound n w (ball_subset_closedBall hw))
  have ht : Summable (fun n ↦ residual (n+1) w) := (summable_nat_add_iff 1).mpr hs
  have he (n : ℕ) : lift n (exp w) - lift n w = residual n w - residual (n+1) w := by
    have hi := lift_identity (residual_an n) hw h₀ h₁
    unfold lift
    rw [residual, sub_neg_eq_add]
    exact sub_eq_iff_eq_add.mp hi
  unfold correction
  rw [← (lift_sum h₁).tsum_sub (lift_sum h₀)]
  simp_rw [he]
  rw [hs.tsum_sub ht, hs.tsum_eq_zero_add, add_sub_cancel_right]
  rfl

end Short.Seed

/-! Extend a strictly increasing analytic coordinate from the basic
interval using the germ identity at its seam. -/

noncomputable section
namespace Short.Seed
open Set Filter Function
open scoped Topology
set_option autoImplicit false

theorem propagate {P : ℝ → Prop}
    (hbase : ∀ x ∈ Ico (0 : ℝ) 1, P x)
    (hstep : ∀ x, P (Real.exp x) ↔ P x) (x : ℝ) : P x := by
  have h (n : ℕ) : ∀ y : ℝ, 0 ≤ y → y < n → P y := by
    induction n with
    | zero => simp +contextual
    | succ n ih =>
      intro y hy hl
      rcases lt_or_ge y 1 with hz | hz
      · exact hbase y ⟨hy,hz⟩
      have hp : 0 < y := zero_lt_one.trans_le hz
      rw [← Real.exp_log hp, hstep]
      apply ih (Real.log y) (Real.log_nonneg hz)
      push_cast at hl
      linarith [Real.log_le_sub_one_of_pos hp]
  rcases lt_or_ge x 0 with hx | hx
  · exact (hstep x).mp (hbase (Real.exp x)
      ⟨(Real.exp_pos _).le, Real.exp_lt_one_iff.mpr hx⟩)
  obtain ⟨n,hn⟩ := exists_nat_gt x
  exact h n x hx hn

def Chart (f : ℝ → ℝ) (x y : ℝ) : Prop :=
  ∃ t ∈ Ico (0 : ℝ) 1, ∃ n m : ℕ,
    Real.exp^[n] x = Real.exp^[m] t ∧ y = f t + m - n

variable {f : ℝ → ℝ}

theorem Chart.base {t : ℝ} (ht : t ∈ Ico (0:ℝ) 1) : Chart f t (f t) :=
  ⟨t,ht,0,0,rfl,by simp⟩

theorem Chart.up {x y : ℝ} (h : Chart f x y) : Chart f (Real.exp x) (y+1) := by
  obtain ⟨t,ht,n,m,he,rfl⟩ := h
  refine ⟨t,ht,n,m+1,?_,by push_cast; ring⟩
  rw [← iterate_succ_apply, iterate_succ_apply', he, iterate_succ_apply']

theorem Chart.down {x y : ℝ} (h : Chart f (Real.exp x) y) : Chart f x (y-1) := by
  obtain ⟨t,ht,n,m,he,rfl⟩ := h
  refine ⟨t,ht,n+1,m,?_,by push_cast; ring⟩
  rwa [iterate_succ_apply]

theorem Chart.has (f : ℝ → ℝ) (x : ℝ) : ∃ y, Chart f x y := by
  apply propagate (P := fun t ↦ ∃ y, Chart f t y) _ _ x
  · exact fun t ht ↦ ⟨f t,Chart.base ht⟩
  · intro t
    exact ⟨fun ⟨y,hy⟩ ↦ ⟨y-1,hy.down⟩, fun ⟨y,hy⟩ ↦ ⟨y+1,hy.up⟩⟩

theorem iterate_ge_one {t : ℝ} (ht : 0 ≤ t) (n : ℕ) : 1 ≤ Real.exp^[n+1] t := by
  rw [iterate_succ_apply']
  apply Real.one_le_exp_iff.mpr
  cases n with
  | zero => exact ht
  | succ k => rw [iterate_succ_apply']; exact (Real.exp_pos _).le

theorem same_chart {t u : ℝ} (ht : t ∈ Ico (0:ℝ) 1) (hu : u ∈ Ico (0:ℝ) 1)
    {m n : ℕ} (he : Real.exp^[m] t = Real.exp^[n] u) : m = n ∧ t = u := by
  induction m generalizing n with
  | zero =>
    cases n with
    | zero => exact ⟨rfl,he⟩
    | succ n =>
      rw [iterate_zero_apply] at he
      exact (ht.2.not_ge (he ▸ iterate_ge_one hu.1 n)).elim
  | succ m ih =>
    cases n with
    | zero =>
      rw [iterate_zero_apply] at he
      exact (hu.2.not_ge (he ▸ iterate_ge_one ht.1 m)).elim
    | succ n =>
      rw [iterate_succ_apply', iterate_succ_apply'] at he
      obtain ⟨rfl,h⟩ := ih (Real.exp_injective he)
      exact ⟨rfl,h⟩

theorem Chart.unique {x y z : ℝ} (hy : Chart f x y) (hz : Chart f x z) : y = z := by
  obtain ⟨t,ht,n,m,he,rfl⟩ := hy
  obtain ⟨u,hu,q,r,he',rfl⟩ := hz
  have hx : Real.exp^[q+m] t = Real.exp^[n+r] u := by
    rw [iterate_add_apply, iterate_add_apply, ← he, ← he',
      ← iterate_add_apply, ← iterate_add_apply, add_comm]
  obtain ⟨h,rfl⟩ := same_chart ht hu hx
  have hc : (q:ℝ)+m = n+r := by exact_mod_cast h
  linarith

def extend (f : ℝ → ℝ) (x : ℝ) : ℝ := Classical.choose (Chart.has f x)

theorem extend_abel (x : ℝ) : extend f (Real.exp x) = extend f x + 1 :=
  Chart.unique (Classical.choose_spec (Chart.has f (Real.exp x)))
    (Classical.choose_spec (Chart.has f x)).up

theorem extend_base {t : ℝ} (ht : t ∈ Ico (0:ℝ) 1) : extend f t = f t :=
  Chart.unique (Classical.choose_spec (Chart.has f t)) (Chart.base ht)

theorem extend_germ (he : ∀ᶠ u in 𝓝 (0:ℝ), f (Real.exp u) = f u + 1)
    {t : ℝ} (ht : t ∈ Ico (0:ℝ) 1) : extend f =ᶠ[𝓝 t] f := by
  rcases ht.1.eq_or_lt with h | h
  · subst t
    filter_upwards [he, eventually_lt_nhds (show (0:ℝ) < 1 from zero_lt_one)] with u hu hu₁
    rcases lt_or_ge u 0 with h | h
    · have hm : Real.exp u ∈ Ico (0 : ℝ) 1 :=
        ⟨(Real.exp_pos _).le, Real.exp_lt_one_iff.mpr h⟩
      rw [← extend_base (f := f) hm, extend_abel] at hu
      linarith
    · exact extend_base ⟨h,hu₁⟩
  · filter_upwards [Ioo_mem_nhds h ht.2] with u hu
    exact extend_base ⟨hu.1.le,hu.2⟩

theorem extend_an (hf : AnalyticOnNhd ℝ f (Icc 0 1))
    (he : ∀ᶠ u in 𝓝 (0:ℝ), f (Real.exp u) = f u + 1) (x : ℝ) :
    AnalyticAt ℝ (extend f) x := by
  apply propagate (P := AnalyticAt ℝ (extend f)) _ _ x
  · exact fun t ht ↦ (hf t ⟨ht.1, ht.2.le⟩).congr (extend_germ he ht).symm
  · intro t
    have han : AnalyticAt ℝ Real.exp t := analyticAt_rexp
    have hn : deriv Real.exp t ≠ 0 := by simp [Real.exp_ne_zero]
    rw [← analyticAt_comp_iff_of_deriv_ne_zero han hn]
    constructor
    · intro h
      have hx : (fun u ↦ (extend f ∘ Real.exp) u - 1) = extend f := by
        funext u
        simp [extend_abel]
      rw [← hx]
      exact h.sub analyticAt_const
    · intro h
      rw [show extend f ∘ Real.exp = (fun u ↦ extend f u + 1) from funext extend_abel]
      exact h.add analyticAt_const

theorem extend_pos (hf : AnalyticOnNhd ℝ f (Icc 0 1))
    (he : ∀ᶠ u in 𝓝 (0:ℝ), f (Real.exp u) = f u + 1)
    (hp : ∀ t ∈ Icc (0:ℝ) 1, 0 < deriv f t) (x : ℝ) :
    0 < deriv (extend f) x := by
  apply propagate (P := fun t ↦ 0 < deriv (extend f) t) _ _ x
  · intro t ht
    rw [(extend_germ he ht).deriv_eq]
    exact hp t ⟨ht.1,ht.2.le⟩
  · intro t
    have hd (y) := (extend_an hf he y).differentiableAt.hasDerivAt
    have he' := (hd (Real.exp t)).comp t (Real.hasDerivAt_exp t)
    rw [show extend f ∘ Real.exp = (fun u ↦ extend f u + 1) from funext extend_abel] at he'
    rw [← he'.unique ((hd t).add_const 1), mul_pos_iff_of_pos_right (Real.exp_pos _)]

end Short.Seed

/-! An ordinary real exponential admits a normalized, real-analytic
Abel coordinate with strictly positive derivative. -/

noncomputable section
namespace Short.Seed
open Set Filter Metric Complex
open scoped Topology
set_option autoImplicit false

def seed (x : ℝ) : ℝ := x + (correction x).re

theorem seed_analytic : AnalyticOnNhd ℝ seed (Icc 0 1) := by
  intro x hx
  have hc := correction_an x (real_tube hx)
  have hr : AnalyticAt ℝ correction (x : ℂ) := hc.restrictScalars
  exact analyticAt_id.add ((reCLM.analyticAt _).comp (hr.comp (ofRealCLM.analyticAt x)))

theorem seed_pos (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : 0 < deriv seed x := by
  have hc := (correction_an x (real_tube hx)).differentiableAt.hasDerivAt.real_of_complex
  have hd : HasDerivAt seed (1 + (deriv correction (x:ℂ)).re) x :=
    (hasDerivAt_id x).add hc
  rw [hd.deriv]
  have hh := (abs_re_le_norm (deriv correction (x:ℂ))).trans_lt (correction_deriv hx)
  linarith [neg_lt_of_abs_lt hh]

theorem seed_abel : ∀ᶠ x in 𝓝 (0:ℝ), seed (Real.exp x) = seed x + 1 := by
  have ht : (0:ℂ) ∈ tube := by simpa using real_tube (x := 0) (by simp)
  have hu : (1:ℂ) ∈ tube := by simpa using real_tube (x := 1) (by simp)
  have h₀ : Tendsto (fun x : ℝ ↦ (x : ℂ)) (𝓝 0) (𝓝 0) := by
    simpa using continuous_ofReal.tendsto 0
  have h₁ : Tendsto (fun x : ℝ ↦ exp x) (𝓝 0) (𝓝 1) := by
    simpa [Function.comp_def] using (continuous_exp.tendsto 0).comp h₀
  filter_upwards [h₀.eventually (ball_mem_nhds 0 (by norm_num : (0:ℝ) < 1/1000)),
    h₀.eventually (open_tube.mem_nhds ht), h₁.eventually (open_tube.mem_nhds hu)]
    with x hx hx₀ hx₁
  have he := congrArg re (correction_identity hx hx₀ hx₁)
  rw [← ofReal_exp] at he
  simp only [sub_re, add_re, one_re, ofReal_re] at he
  unfold seed
  linarith

end Short.Seed

namespace Short
open Seed

theorem exists_analytic_abel : ∃ A : ℝ → ℝ, (∀ x, AnalyticAt ℝ A x) ∧ A 1 = 0 ∧
    (∀ x, A (Real.exp x) = A x + 1) ∧ (∀ x, 0 < deriv A x) := by
  have ha := extend_an seed_analytic seed_abel
  let A : ℝ → ℝ := fun x ↦ extend seed x - extend seed 1
  refine ⟨A, fun x ↦ (ha x).sub analyticAt_const, sub_self _, ?_, ?_⟩
  · intro x
    dsimp only [A]
    rw [extend_abel]
    ring
  · intro x
    have hd : HasDerivAt A (deriv (extend seed) x) x :=
      (ha x).differentiableAt.hasDerivAt.sub_const _
    rw [hd.deriv]
    exact extend_pos seed_analytic seed_abel seed_pos x

end Short
