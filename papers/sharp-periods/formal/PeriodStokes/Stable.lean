module

public import PeriodStokes.Secant
public import PeriodStokes.Estimate

@[expose] public section

/-!
# Stability of integrals under uniform approximation

For a fixed semialgebraic graph budget, uniform
closeness of maps implies closeness of the integrals
of a fixed continuous differential form. The
derivatives may be unbounded.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Stokes

open SharpLN.LN Set MeasureTheory Cycles Volumes Filter
open scoped Topology

variable {n m d e : ℕ} {S : Set (RealSpace n)} {K : Set (RealSpace m)}
  {g f : RealSpace n → RealSpace m} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {ω : RealSpace m → Form n m E}

def pulled (ω : RealSpace m → Form n m E) (t : ℝ) (y : RealSpace (m+m)) : Form n (m+m) E :=
  (ω (project m t y)).compContinuousLinearMap (project m t)

theorem pulled_at {t : ℝ} {y : RealSpace (m+m)} (h : ContinuousAt ω (project m t y)) :
    ContinuousAt (Function.uncurry (pulled ω)) (t,y) := by
  have hp : Continuous (fun z : ℝ × RealSpace (m+m) => project m z.1) :=
    (project_continuous m).comp continuous_fst
  have hc : Continuous (fun z : ℝ × RealSpace (m+m) => (ContinuousAlternatingMap.compContinuousLinearMapCLM
      (project m z.1) : Form n m E →L[ℝ] Form n (m+m) E)) :=
    ContinuousAlternatingMap.continuous_compContinuousLinearMapCLM.comp hp
  exact hc.continuousAt.clm_apply (h.comp_of_eq (hp.clm_apply continuous_snd).continuousAt rfl)

def variation (ω : RealSpace m → Form n m E) (t : ℝ) (y : RealSpace (m+m)) :=
  pulled ω t y - pulled ω 0 y

omit [NormedSpace ℝ E] in
private theorem point_at {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (F : ℝ × X → Y) (g : Y → E) (y : X) (h : ContinuousAt F (0,y)) (hg : Continuous g)
    {b : ℝ} (hb : 0 < b) :
    ∀ᶠ z in 𝓝 ((0 : ℝ),y), ‖g (F z) - g (F (0,z.2))‖ < b := by
  have hp : Continuous (fun z : ℝ × X => ((0 : ℝ),z.2)) := continuous_const.prodMk continuous_snd
  have hv := hg.continuousAt.comp h
  have hv₀ : ContinuousAt (fun z : ℝ × X => g (F (0,z.2))) (0,y) :=
    hv.comp_of_eq (hp.continuousAt (x := ((0 : ℝ),y))) rfl
  exact (hv.sub hv₀).norm.eventually_lt continuousAt_const (by simpa using hb)

theorem variation_point {y : RealSpace (m+m)} (hω : ContinuousAt ω (project m 0 y))
    (v : Fin n → RealSpace (m+m)) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ z : ℝ × RealSpace (m+m) in 𝓝 (0,y), ‖variation ω z.1 z.2 v‖ < b :=
  point_at (Function.uncurry (pulled ω)) (fun w => w v) y (pulled_at hω) (continuous_eval_const _) hb

theorem variation_small (hk : IsCompact K) (hω : ∀ y ∈ K, ContinuousAt ω y) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ t : ℝ in 𝓝 0, ∀ y ∈ target K, ∀ I : Fin n → Fin (m+m),
      ‖variation ω t y (frame (m+m) ∘ I)‖ < b := by
  apply (target_compact hk).eventually_forall_of_forall_eventually
  intro y hy
  exact eventually_all.mpr (fun I => variation_point (hω _ (target_old hy)) (frame (m+m) ∘ I) hb)

theorem density_pulled {s : RealSpace n → RealSpace (m+m)} (t : ℝ) {x : RealSpace n}
    (hx : DifferentiableAt ℝ s x) :
    density s (pulled ω t) x = density (project m t ∘ s) ω x := by
  unfold density
  rw [((project m t).hasFDerivAt.comp x hx.hasFDerivAt).fderiv]
  rfl

theorem variation_integral {t : ℝ} (ht : t ≠ 0) (hg : Signs (mapGraph S g) d) (hf : Signs (mapGraph S f) e)
    (hs : IsCompact S) (hg' : ContinuousOn g S) (hf' : ContinuousOn f S)
    (hω : ContinuousOn ω (g '' S)) (hω' : ContinuousOn ω (f '' S)) :
    ∫ x in S, density (secant g f t) (variation ω t) x =
      (∫ x in S, density f ω x) - ∫ x in S, density g ω x := by
  rw [← integral_sub (density_integrable hf hs hf' hω') (density_integrable hg hs hg' hω)]
  apply integral_congr_ae
  have ha := analytic_ae (secant_signs ht hg hf)
  filter_upwards [ae_restrict_of_ae ha,ae_restrict_mem hs.isClosed.measurableSet] with x hx hxs
  have hd := (hx hxs).differentiableAt (by simp)
  change density (secant g f t) (pulled ω t) x - density (secant g f t) (pulled ω 0) x = _
  rw [density_pulled _ hd,density_pulled _ hd,
    show project m t ∘ secant g f t = f from funext (secant_new ht),
    show project m 0 ∘ secant g f t = g from funext secant_old]

theorem integral_stable (hg : Signs (mapGraph S g) d) (hs : IsCompact S) (hc : ContinuousOn g S)
    (hω : ∀ y ∈ g '' S, ContinuousAt ω y) (e : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ f : RealSpace n → RealSpace m, Signs (mapGraph S f) e → ContinuousOn f S →
      ContinuousOn ω (f '' S) → (∀ x ∈ S, ‖f x - g x‖ ≤ δ) →
        ‖(∫ x in S, density f ω x) - ∫ x in S, density g ω x‖ < ε := by
  let B := estimate n (m+m) (d+e) (target (g '' S))
  have hB : 0 ≤ B := estimate_nonneg _ _ _ _
  let b := ε/(B+1)
  have hb : 0 < b := div_pos he (by linarith)
  have hk := hs.image_of_continuousOn hc
  have hv := variation_small hk hω hb
  have hz : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨δ,hδ,hv⟩ := (hz.and (hv.filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨δ,hδ,fun f hf hf' hω' hfg => ?_⟩
  rw [← variation_integral hδ.ne' hg hf hs hc hf' (fun y hy => (hω y hy).continuousWithinAt) hω']
  have hm := secant_target hδ hfg
  refine (coefficient_bound (secant_signs hδ.ne' hg hf) hs (secant_continuous hc hf')
    (target_compact hk) hm hb.le (fun x hx I => (hv _ (hm hx) I).le)).trans_lt ?_
  change B * b < ε
  have h : b * (B+1) = ε := div_mul_cancel₀ _ (by linarith)
  linarith


end SharpPeriods.Stokes
