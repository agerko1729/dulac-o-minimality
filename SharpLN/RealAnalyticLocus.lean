module

public import SharpLN.LogNoetherian
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Normed.Module.Convex

@[expose] public section

/-!
# Uniqueness of a holomorphic germ from its restriction to the real locus

For z sufficiently near a real center, the line
Re(z)+t Im(z) stays in the neighborhood of analyticity for
every complex parameter t of modulus at most one.
The one-variable identity principle then reaches t=i.
-/

namespace SharpLN.LN

open Set Filter Metric
open scoped Topology

set_option autoImplicit false

noncomputable section

variable {n : ℕ}

private def line (z : Space n) (t : ℂ) : Space n :=
  fun i => ((z i).re : ℂ) + ((z i).im : ℂ)*t

private theorem continuous_line : Continuous (fun p : Space n × ℂ => line p.1 p.2) := by
  unfold line
  fun_prop

private theorem line_eq (z : Space n) : line z Complex.I = z :=
  funext fun _ => Complex.re_add_im _

private theorem real_line (x : RealSpace n) (t : ℂ) : line (liftReal x) t = liftReal x := by
  funext i
  simp [line,liftReal]

private theorem line_analytic (z : Space n) (t : ℂ) : AnalyticAt ℂ (line z) t :=
  AnalyticAt.pi fun _ => analyticAt_const.add (analyticAt_const.mul analyticAt_id)

private theorem real_disk {f g : ℂ → ℂ} (h : ∀ x : ℝ, 0 < x → x ≤ 1 → f x = g x) :
    (0 : ℂ) ∈ closure ({z | f z = g z} \ {0}) := by
  apply Metric.mem_closure_iff.mpr
  intro ε he
  let x := min ε 1 / 2
  have hx : 0 < x := by unfold x; positivity
  have hx' : x < min ε 1 := half_lt_self (lt_min he zero_lt_one)
  refine ⟨x,⟨h x hx (hx'.le.trans (min_le_right _ _)), by simpa using hx.ne'⟩,?_⟩
  simpa [dist_zero_left,Complex.norm_real,abs_of_pos hx] using hx'.trans_le (min_le_left _ _)

theorem real_germ {f g : Space n → ℂ} {x : RealSpace n}
    (hf : AnalyticAt ℂ f (liftReal x)) (hg : AnalyticAt ℂ g (liftReal x))
    (he : ∀ᶠ z in 𝓝 (liftReal x), (∀ i, (z i).im = 0) → f z = g z) :
    f =ᶠ[𝓝 (liftReal x)] g := by
  let B := closedBall (0 : ℂ) 1
  let P := fun z => AnalyticAt ℂ f z ∧ AnalyticAt ℂ g z ∧ ((∀ i, (z i).im = 0) → f z = g z)
  have hP : ∀ᶠ z in 𝓝 (liftReal x), P z :=
    hf.eventually_analyticAt.and (hg.eventually_analyticAt.and he)
  have hq : ∀ᶠ z in 𝓝 (liftReal x), ∀ t ∈ B, P (line z t) := by
    apply (isCompact_closedBall _ _).eventually_forall_of_forall_eventually
    intro t _
    have ht := continuous_line.tendsto (liftReal x,t)
    rw [real_line] at ht
    exact ht.eventually hP
  filter_upwards [hq] with z hz
  have ha : AnalyticOnNhd ℂ (f ∘ line z) B := fun t ht => (hz t ht).1.comp (line_analytic _ _)
  have hb : AnalyticOnNhd ℂ (g ∘ line z) B := fun t ht => (hz t ht).2.1.comp (line_analytic _ _)
  have hd := ha.eqOn_of_preconnected_of_mem_closure hb
    (convex_closedBall _ _).isPreconnected (mem_closedBall_self zero_le_one)
    (real_disk fun t ht ht' => (hz t (by simpa [B,Complex.norm_real,abs_of_pos ht] using ht')).2.2
      (fun i => by simp [line]))
  simpa [line_eq] using hd (show Complex.I ∈ B by simp [B])

end

end SharpLN.LN
