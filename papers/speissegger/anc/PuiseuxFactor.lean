module
public import Speissegger.Descent.Depress
public import Mathlib.Analysis.Analytic.Order

/-! Removal of a common horizontal power from a nonzero analytic germ.
Repeated division must stop. A line joining the centre to a nonzero
value in a convex analytic neighbourhood bounds the possible orders. -/

@[expose] public section
noncomputable section
open Set Filter Topology Hilbert16.Interior
namespace Speissegger.Puiseux
set_option autoImplicit false

theorem factor₁ {F : ℝ → ℝ} (ha : AnalyticAt ℝ F 0)
    (hn : ¬ F =ᶠ[𝓝 0] (fun _ => 0)) :
    ∃ (k : ℕ) (G : ℝ → ℝ), AnalyticAt ℝ G 0 ∧
      (∀ᶠ p in 𝓝 0, F p = p ^ k * G p) ∧ G 0 ≠ 0 := by
  obtain ⟨k,G,hg,hv,he⟩ := ha.exists_eventuallyEq_pow_smul_nonzero_iff.mpr hn
  exact ⟨k,G,hg,by simpa only [sub_zero,smul_eq_mul] using he,hv⟩

theorem factor {F : ℝ × ℝ → ℝ} {v : ℝ} (ha : AnalyticAt ℝ F (0,v))
    (hn : ¬ F =ᶠ[𝓝 (0,v)] (fun _ => 0)) :
    ∃ (k : ℕ) (G : ℝ × ℝ → ℝ), AnalyticAt ℝ G (0,v) ∧
      (∀ᶠ p in 𝓝 (0,v), F p = p.1 ^ k * G p) ∧
      ¬ (fun w => G (0,w)) =ᶠ[𝓝 v] (fun _ => 0) := by
  by_contra bad
  let a : ℝ × ℝ := (0,v)
  have powers (k : ℕ) : ∃ G : ℝ × ℝ → ℝ, AnalyticAt ℝ G a ∧
      ∀ᶠ p in 𝓝 a, F p = p.1 ^ k * G p := by
    induction k with
    | zero => exact ⟨F,ha,.of_forall fun _ => by simp⟩
    | succ k ih =>
      obtain ⟨G,ag,eg⟩ := ih
      have hz : ∀ᶠ t in 𝓝 v, G (0,t) = 0 := by
        by_contra no
        exact bad ⟨k,G,ag,eg,no⟩
      have swap (p : ℝ × ℝ) : AnalyticAt ℝ (fun w : ℝ × ℝ => (w.2,w.1)) p :=
        analyticAt_snd.prod analyticAt_fst
      obtain ⟨J,aj,ej,_⟩ := Root.divide (ag.comp_of_eq (swap (v,0)) rfl)
      refine ⟨fun w => J (w.2,w.1),aj.comp_of_eq (swap a) rfl,?_⟩
      filter_upwards [eg, (swap a).continuousAt.tendsto.eventually ej,
        continuousAt_snd.tendsto.eventually hz] with w hw hj hv
      change G w = G (0,w.2) + w.1 * J (w.2,w.1) at hj
      rw [hw,hj,hv,zero_add,pow_succ,mul_assoc]
  obtain ⟨r,hr,har⟩ := Metric.mem_nhds_iff.mp ha.eventually_analyticAt
  apply hn
  filter_upwards [Metric.ball_mem_nhds a hr] with z hz
  let p := fun t : ℝ => a + t • (z-a)
  have p0 : p 0 = a := by simp [p]
  have p1 : p 1 = z := by simp [p]
  have ap (t : ℝ) : AnalyticAt ℝ p t := by unfold p; fun_prop
  have af : AnalyticOnNhd ℝ (F ∘ p) (Icc 0 1) := by
    intro t ht
    exact (har ((convex_ball a r).add_smul_sub_mem (Metric.mem_ball_self hr) hz ht)).comp_of_eq (ap t) rfl
  have init : (0:ℝ) ∈ Icc 0 1 := ⟨le_rfl,zero_le_one⟩
  have hline : (F ∘ p) =ᶠ[𝓝 0] (fun _ => 0) := by
    by_contra no
    obtain ⟨n,g,hg,hne,he⟩ := (af 0 init).exists_eventuallyEq_pow_smul_nonzero_iff.mpr no
    obtain ⟨J,hj,heq⟩ := powers (n+1)
    have hp : Tendsto p (𝓝[>] (0:ℝ)) (𝓝 a) := p0 ▸ (ap 0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have heq' : g =ᶠ[𝓝[>] 0] (fun t => t * z.1^(n+1) * J (p t)) := by
      filter_upwards [self_mem_nhdsWithin,he.filter_mono nhdsWithin_le_nhds,hp.eventually heq]
        with t ht e₁ e₂
      have fst : (p t).1 = t*z.1 := by simp [p,a]
      simp only [Function.comp_apply,sub_zero,smul_eq_mul] at e₁
      rw [fst,mul_pow,pow_succ] at e₂
      apply mul_left_cancel₀ (pow_ne_zero n (ne_of_gt (show 0 < t from ht)))
      rw [← e₁,e₂]
      ring
    have hcont : ContinuousAt (fun t => t * z.1^(n+1) * J (p t)) 0 :=
      (continuousAt_id.mul continuousAt_const).mul ((hj.comp_of_eq (ap 0) p0).continuousAt)
    apply hne
    simpa using tendsto_nhds_unique (hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      ((hcont.tendsto.mono_left nhdsWithin_le_nhds).congr' heq'.symm)
  have hh := af.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_Icc init hline
  simpa [p1] using hh (show (1:ℝ) ∈ Icc 0 1 from ⟨zero_le_one,le_rfl⟩)

end Speissegger.Puiseux
