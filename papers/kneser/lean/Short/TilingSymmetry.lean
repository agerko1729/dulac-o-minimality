import Short.TilingConvex
import Mathlib.Analysis.Calculus.Deriv.Star

/-! Analytic continuation from the real line gives the seam identity
and reflection on the initial region. -/
noncomputable section
open Set Function Filter Metric
open scoped Topology
namespace Short.Kneser

theorem real_germs {S : Set ℂ} {c : ℝ} (hc : (c : ℂ) ∈ S) (hs : IsPreconnected S)
    {F G : ℂ → ℂ} (hf : AnalyticOnNhd ℂ F S) (hg : AnalyticOnNhd ℂ G S)
    (he : ∀ x : ℝ, F x = G x) {z : ℂ} (hz : z ∈ S) : F =ᶠ[𝓝 z] G := by
  have hh : (c : ℂ) ∈ closure ({z | F z = G z} \ {(c : ℂ)}) := by
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    refine ⟨↑(c+ε/2),⟨he _,?_⟩,?_⟩
    · intro h
      have ht := Complex.ofReal_injective (mem_singleton_iff.mp h)
      linarith
    · rw [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]
      constructor <;> linarith
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp
    ((hf z hz).eventually_analyticAt.and (hg z hz).eventually_analyticAt)
  have hU := IsPreconnected.union z hz (mem_ball_self hr) hs (convex_ball z r).isPreconnected
  have hf' : AnalyticOnNhd ℂ F (S ∪ ball z r) := fun w h =>
    h.elim (hf w) (fun h => (hb h).1)
  have hg' : AnalyticOnNhd ℂ G (S ∪ ball z r) := fun w h =>
    h.elim (hg w) (fun h => (hb h).2)
  have hv := hf'.eqOn_of_preconnected_of_mem_closure hg' hU (mem_union_left _ hc) hh
  filter_upwards [ball_mem_nhds z hr] with w hw
  exact hv (mem_union_right _ hw)

variable {L : ℂ} {F : ℂ → ℂ} {A : ℝ → ℝ}

theorem initialMap_of_real (hL : IsUpperFixed L)
    (hf : AnalyticOnNhd ℂ F (initialRegion L)) (hi : InjOn F (initialRegion L))
    (hr : ∀ x : ℝ, F x = A x) (he : ∀ x, A (Real.exp x) = A x + 1) :
    InitialMap L F := by
  refine ⟨hL,hf,hi,?_⟩
  intro z hz hz'
  let S := {z ∈ tile L.re | z.re = L.re}
  have h1 : AnalyticOnNhd ℂ (F ∘ Complex.exp) S := fun w hw =>
    (hf _ (hL.exp_seam hw.1 hw.2)).comp analyticAt_cexp
  have h2 : AnalyticOnNhd ℂ (fun w => F w + 1) S := fun w hw =>
    (hf _ (hL.tile_subset hw.1)).add analyticAt_const
  have he' (x : ℝ) : (F ∘ Complex.exp) x = F x + 1 := by
    simp only [comp_apply, ← Complex.ofReal_exp, hr, he, Complex.ofReal_add, Complex.ofReal_one]
  exact real_germs (S := S) ⟨hL.mem_real_left,rfl⟩ (seam_convex _).isPreconnected h1 h2 he' ⟨hz,hz'⟩

theorem InitialMap.reflection (H : InitialMap L F) (hr : ∀ x : ℝ, F x = A x)
    (z : ℂ) (hz : z ∈ initialRegion L) : F (star z) = star (F z) := by
  let G := fun z : ℂ => star (F (star z))
  have hg : AnalyticOnNhd ℂ G (initialRegion L) := by
    intro w hw
    apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
    have he := (H.analytic _ (star_mem_initialRegion hw)).eventually_analyticAt
    filter_upwards [(continuous_star.tendsto w).eventually he] with y hy
    have hd := hy.differentiableAt.conj_conj
    change DifferentiableAt ℂ G (star (star y)) at hd
    rwa [star_star] at hd
  have he : ∀ x : ℝ, F x = G x := by intro x; simp [G,hr]
  have hh := real_germs (H.pt.tile_subset H.pt.mem_real_left)
    H.pt.convex.isPreconnected H.analytic hg he hz
  simpa only [G, star_star] using (congrArg star hh.self_of_nhds).symm

end Short.Kneser
