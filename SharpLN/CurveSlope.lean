module

public import SharpLN.CurveGerm
import Mathlib.Analysis.Calculus.ContDiff.RCLike

@[expose] public section

/-!
# Local Lipschitz graphs with a weighted choice of parameter

Choose the largest weighted coordinate differential on the complex
tangent line. On a sufficiently small neighborhood all weighted
coordinates are controlled by this one, with any fixed loss
strictly larger than one.
-/

namespace SharpLN.Annular.Curve

open Set Function Filter Ray
open scoped Topology NNReal

noncomputable section

set_option autoImplicit false

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
  {F : V ι → V ι} {i : ι} {f : V ι → ℂ} {x : V ι} {ψ : ℂ → V ι}

def kernel (F : V ι → V ι) (i : ι) (x : V ι) : Set (V ι) :=
  {v | ∀ j ≠ i, fderiv ℂ F x v j = 0}

omit [DecidableEq ι] in
theorem tangent (hF : ContDiffAt ℂ 1 F x) (hf : ContDiffAt ℂ 1 f x)
    (hc : ψ (f x) = x) (ha : AnalyticAt ℂ ψ (f x))
    (hr : ∀ᶠ t in 𝓝 (f x), f (ψ t) = t ∧ ψ t ∈ locus F i) (w : ℂ) :
    fderiv ℂ f x (fderiv ℂ ψ (f x) w) = w ∧ fderiv ℂ ψ (f x) w ∈ kernel F i x := by
  have ha' := ha.differentiableAt
  have h := (hf.differentiableAt one_ne_zero).hasFDerivAt
  have h' : HasFDerivAt f (fderiv ℂ f x) (ψ (f x)) := by rwa [hc]
  have hcomp := h'.comp (f x) ha'.hasFDerivAt
  have he : f ∘ ψ =ᶠ[𝓝 (f x)] id := hr.mono fun _ ht => ht.1
  refine ⟨DFunLike.congr_fun (hcomp.unique ((hasFDerivAt_id _).congr_of_eventuallyEq he)) w, ?_⟩
  intro j hj
  have hh := (hasFDerivAt_apply j (F x)).comp x (hF.differentiableAt one_ne_zero).hasFDerivAt
  have hz : HasFDerivAt (fun y => F y j) ((ContinuousLinearMap.proj j).comp (fderiv ℂ F x))
      (ψ (f x)) := by rw [hc]; exact hh
  have hzero : (fun y => F y j) ∘ ψ =ᶠ[𝓝 (f x)] (fun _ => 0) := hr.mono fun _ ht => ht.2 j hj
  exact DFunLike.congr_fun
    ((hz.comp _ ha'.hasFDerivAt).unique ((hasFDerivAt_const _ _).congr_of_eventuallyEq hzero)) w

omit [Fintype ι] [DecidableEq ι] in
private theorem span (hp : Pivot F i f x) {u v : V ι} (hu : u ∈ kernel F i x)
    (hu' : fderiv ℂ f x u = 1) (hv : v ∈ kernel F i x) :
    v = fderiv ℂ f x v • u := by
  apply sub_eq_zero.mp
  apply hp
  · simp [hu']
  · intro j hj
    simp [hu j hj, hv j hj]

variable (c : κ → V ι → ℂ) (σ : κ → ℝ)

theorem dominant (hx : x ∈ locus F i) (hF : ContDiffAt ℂ 1 F x)
    (hf : ∀ k, ContDiffAt ℂ 1 (c k) x) (hp : ∃ k, Pivot F i (c k) x) (hσ : ∀ k, 0 < σ k) :
    ∃ k, Pivot F i (c k) x ∧ ∀ v ∈ kernel F i x, ∀ j,
      σ j * ‖fderiv ℂ (c j) x v‖ ≤ σ k * ‖fderiv ℂ (c k) x v‖ := by
  obtain ⟨p, hp⟩ := hp
  obtain ⟨ψ, hψ, ha, hr, _⟩ := germ hx hF (hf p) hp
  let u := fderiv ℂ ψ (c p x) 1
  obtain ⟨hu, hu'⟩ := tangent hF (hf p) hψ ha hr 1
  let e (j : κ) := σ j * ‖fderiv ℂ (c j) x u‖
  obtain ⟨k, _, hk⟩ := Finset.exists_max_image Finset.univ e ⟨p, Finset.mem_univ p⟩
  have hv (v : V ι) (h : v ∈ kernel F i x) (j : κ) :
      σ j * ‖fderiv ℂ (c j) x v‖ ≤ σ k * ‖fderiv ℂ (c k) x v‖ := by
    have he := mul_le_mul_of_nonneg_left (hk j (Finset.mem_univ j)) (norm_nonneg (fderiv ℂ (c p) x v))
    rw [span hp hu' hu h, map_smul, map_smul, norm_smul, norm_smul]
    simpa only [e, mul_left_comm] using he
  refine ⟨k, ?_, hv⟩
  intro v h₁ h₂
  apply hp _ _ h₂
  have h := hv v h₂ p
  rw [h₁, norm_zero, mul_zero] at h
  exact norm_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right h (hσ p)) (norm_nonneg _))

/-- The pivot remains regular, and the distortion bound applies
to every pair of points of the curve in the neighborhood. -/
theorem local_graph (hx : x ∈ locus F i) (hF : ContDiffAt ℂ 1 F x)
    (hf : ∀ k, ContDiffAt ℂ 1 (c k) x) (hp : ∃ k, Pivot F i (c k) x)
    (hσ : ∀ k, 0 < σ k) {δ : ℝ} (hδ : 1 < δ) :
    ∃ k, ∃ U ∈ 𝓝 x, (∀ y ∈ U, Pivot F i (c k) y) ∧
      InjOn (c k) (U ∩ locus F i) ∧ ∀ y ∈ U ∩ locus F i, ∀ z ∈ U ∩ locus F i, ∀ j,
        σ j * dist (c j y) (c j z) ≤ δ * σ k * dist (c k y) (c k z) := by
  obtain ⟨k, hk, hd⟩ := dominant c σ hx hF hf hp hσ
  obtain ⟨ψ, hψ, ha, hr, hl⟩ := germ hx hF (hf k) hk
  have h (j : κ) : ∃ W ∈ 𝓝 (c k x), ∀ s ∈ W, ∀ t ∈ W,
      σ j * dist (c j (ψ s)) (c j (ψ t)) ≤ δ * σ k * dist s t := by
    have hc : ContDiffAt ℂ 1 (c j ∘ ψ) (c k x) :=
      (hψ.symm ▸ hf j).comp (c k x) ha.contDiffAt
    have he : fderiv ℂ (c j ∘ ψ) (c k x) =
        (fderiv ℂ (c j) x).comp (fderiv ℂ ψ (c k x)) := by
      rw [fderiv_comp _ (by rw [hψ]; exact (hf j).differentiableAt one_ne_zero) ha.differentiableAt, hψ]
    have hz := div_pos (hσ k) (hσ j)
    have hnorm : ‖fderiv ℂ (c j ∘ ψ) (c k x)‖ ≤ σ k / σ j := by
      apply ContinuousLinearMap.opNorm_le_bound _ hz.le
      intro w
      rw [he, ContinuousLinearMap.comp_apply, div_mul_eq_mul_div, le_div_iff₀ (hσ j), mul_comm]
      obtain ⟨hw, hw'⟩ := tangent hF (hf k) hψ ha hr w
      simpa only [hw] using hd _ hw' j
    let L : ℝ≥0 := ⟨δ * (σ k / σ j), mul_nonneg (zero_lt_one.trans hδ).le hz.le⟩
    have hL : ‖fderiv ℂ (c j ∘ ψ) (c k x)‖₊ < L :=
      hnorm.trans_lt (lt_mul_of_one_lt_left hz hδ)
    obtain ⟨W, hW, hLip⟩ := (hc.hasStrictFDerivAt one_ne_zero).exists_lipschitzOnWith_of_nnnorm_lt L hL
    refine ⟨W, hW, fun s hs t ht => ?_⟩
    have hv := hLip.dist_le_mul s hs t ht
    change dist (c j (ψ s)) (c j (ψ t)) ≤ δ * (σ k / σ j) * dist s t at hv
    rwa [← mul_div_assoc, div_mul_eq_mul_div, le_div_iff₀ (hσ j), mul_comm] at hv
  choose W hW hdist using h
  have hu : ∀ᶠ y in 𝓝 x, ∀ j, c k y ∈ W j :=
    eventually_all.mpr fun j => (hf k).continuousAt.preimage_mem_nhds (hW j)
  let U := {y | Pivot F i (c k) y ∧ (y ∈ locus F i → ψ (c k y) = y) ∧ ∀ j, c k y ∈ W j}
  refine ⟨k, U, (hk.eventually hF (hf k)).and (hl.and hu), fun _ h => h.1, ?_, ?_⟩
  · intro y hy z hz he
    exact (hy.1.2.1 hy.2).symm.trans ((congrArg ψ he).trans (hz.1.2.1 hz.2))
  intro y hy z hz j
  simpa only [hy.1.2.1 hy.2, hz.1.2.1 hz.2] using hdist j _ (hy.1.2.2 j) _ (hz.1.2.2 j)

end

end SharpLN.Annular.Curve
