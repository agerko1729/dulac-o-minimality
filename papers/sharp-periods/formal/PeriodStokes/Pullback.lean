module

public import PeriodStokes.Divergence
public import PeriodCycles.Smooth
public import Mathlib.Analysis.Calculus.FDeriv.ContinuousAlternatingMap

@[expose] public section

/-!
# Pullback by a semialgebraic map with Lipschitz derivative
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Stokes

open SharpLN.LN Set MeasureTheory Cycles Volumes Filter
open scoped Topology

variable {k n m d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def pullback (f : RealSpace k → RealSpace m) (ω : RealSpace m → Form n m E) (x : RealSpace k) :=
  (ω (f x)).compContinuousLinearMap (fderiv ℝ f x)

variable {f : RealSpace k → RealSpace m} {ω : RealSpace m → Form n m E}

theorem continuousAt_ext {y : RealSpace m} (hy : ContDiffAt ℝ 1 ω y) : ContinuousAt (extDeriv ω) y :=
  (ContinuousAlternatingMap.alternatizeUncurryFinCLM (𝕜 := ℝ) (n := n) (E := RealSpace m) (F := E)).continuous.continuousAt.comp
    (hy.continuousAt_fderiv one_ne_zero)

private theorem composite_lip {X Y Z A : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    [NormedAddCommGroup Z] [NormedAddCommGroup A]
    {u : X → Y} {v : X → Z} {F : Y × Z → A} {S : Set X}
    (hs : IsCompact S) (hu : LocallyLipschitzOn S u) {K : NNReal} (hv : LipschitzWith K v)
    (hF : LocallyLipschitz F) : ∃ L, LipschitzOnWith L (fun x => F (u x,v x)) S := by
  obtain ⟨L,hL⟩ := hu.exists_lipschitzOnWith_of_compact hs
  have hb := hL.prodMk hv.lipschitzOnWith
  obtain ⟨M,hM⟩ := hF.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (hs.image_of_continuousOn hb.continuousOn)
  exact ⟨_,hM.comp hb (mapsTo_image _ _)⟩

theorem pullback_lip (hf : ContDiff ℝ 1 f) {K : NNReal} (hl : LipschitzWith K (fderiv ℝ f))
    (hw : ∀ x ∈ simplex k, ContDiffAt ℝ 1 ω (f x)) :
    ∃ A, LipschitzOnWith A (pullback f ω) (simplex k) := by
  let c := fun z : Form n m E × (RealSpace k →L[ℝ] RealSpace m) => z.1.compContinuousLinearMap z.2
  have h₁ : LocallyLipschitzOn (simplex k) (ω ∘ f) := by
    intro x hx
    obtain ⟨L,U,hu,h⟩ := ((hw x hx).comp x hf.contDiffAt).exists_lipschitzOnWith
    exact ⟨L,U,mem_nhdsWithin_of_mem_nhds hu,h⟩
  have hc : LocallyLipschitz c := fun z =>
    (ContinuousAlternatingMap.hasStrictFDerivAt_compContinuousLinearMap z).exists_lipschitzOnWith
  exact composite_lip (compact_simplex _) h₁ hl hc

theorem pullback_diff {x : RealSpace k} (hw : DifferentiableAt ℝ ω (f x)) (hf : ContDiffAt ℝ ⊤ f x) :
    DifferentiableAt ℝ (pullback f ω) x := by
  have h := (hw.comp x (hf.differentiableAt (by simp))).hasFDerivAt
  have hd := ((hf.fderiv_right (m := 1) le_top).differentiableAt one_ne_zero).hasFDerivAt
  exact (h.continuousAlternatingMapCompContinuousLinearMap hd).differentiableAt

theorem simplex_comp (hf : Differentiable ℝ f) {u : RealSpace n → RealSpace k} (hu : Differentiable ℝ u) :
    simplexIntegral (f ∘ u) ω = simplexIntegral u (pullback f ω) := by
  unfold simplexIntegral
  apply setIntegral_congr_fun (compact_simplex _).isClosed.measurableSet
  intro x _
  unfold density
  rw [fderiv_comp x (hf _) (hu x)]
  rfl

variable [FiniteDimensional ℝ E]

theorem smooth_stokes {f : RealSpace (n+1) → RealSpace m} (hg : Signs (mapGraph univ f) d)
    (hf : ContDiff ℝ 1 f) {K : NNReal} (hl : LipschitzWith K (fderiv ℝ f))
    (hw : ∀ x ∈ simplex (n+1), ContDiffAt ℝ 1 ω (f x)) :
    simplexIntegral f (extDeriv ω) = simplexIntegral (f ∘ top 0) ω -
      ∑ i : Fin (n+1), sign i • simplexIntegral (f ∘ bottom i) ω := by
  have ha : ∀ᵐ x : RealSpace (n+1), ContDiffAt ℝ ⊤ f x :=
    (analytic_ae hg).mono (fun _ hx => hx (mem_univ _))
  have hb := divergence (pullback_lip hf hl hw).choose_spec
    (ha.mono (fun x hx hxs => pullback_diff ((hw x hxs).differentiableAt one_ne_zero) hx))
  have ht := simplex_comp (ω := ω) (hf.differentiable one_ne_zero)
    (fun x => (top_derivative (0 : Fin (n+1)) x).differentiableAt)
  have hj (i : Fin (n+1)) := simplex_comp (ω := ω) (hf.differentiable one_ne_zero)
    (fun x => (bottom_derivative i x).differentiableAt)
  simp only [ht,hj,← hb]
  unfold simplexIntegral
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae ha,ae_restrict_mem (compact_simplex _).isClosed.measurableSet] with x hx hm
  have he := extDeriv_pullback ((hw x hm).differentiableAt one_ne_zero) hx le_top
  change (extDeriv ω (f x)) (columns (fderiv ℝ f x)) = _
  rw [show extDeriv (pullback f ω) x = _ from he]
  rfl

end SharpPeriods.Stokes
