module

public import DulacOmin.ResolutionPullback
public import DulacOmin.ResolutionLinear

@[expose] public section

/-!
# Invariance of the divisor and exclusion of node spectrum

A branch of the divisor carries a constant value of the pulled-back
integral. A transverse crossing would spread that value over an open
set. Hence the generator is tangent everywhere on each branch.
The coordinate duplication in `zero_forward` is the local version of
`DulacOmin.Returns.Segment.line` in `ReturnUniqueness.lean`.
-/

noncomputable section
open Set Function Filter Topology Dulac Dulac.Surface
namespace DulacOmin.Resolution

private theorem zero_forward {Y : Plane → Plane} {K : Set Plane} {x y : Plane}
    (ha : AnalyticOnNhd ℝ Y K) (p : Plane →L[ℝ] ℝ) (i : Plane × ℝ → Plane)
    (hi : ∀ z, AnalyticAt ℝ i z) (he : ∀ z, i (z,p z) = z)
    (ht : ∀ z ∈ K, i (z,0) ∈ K ∧ p (Y (i (z,0))) = 0)
    (h : Runs Y K x y) (hz : p x = 0) : p y = 0 := by
  obtain ⟨t,γ,hp,rfl,rfl,hγ⟩ := h
  let G := fun w : ℝ × Plane × ℝ => (Y w.2.1,p (Y (i w.2)))
  have hg (z : Plane × ℝ) (h₁ : z.1 ∈ K) (h₂ : i z ∈ K) : AnalyticAt ℝ G (0,z) :=
    ((ha _ h₁).comp_of_eq (analyticAt_fst.comp analyticAt_snd) rfl).prod
      ((p.analyticAt _).comp ((ha _ h₂).comp_of_eq ((hi z).comp_of_eq analyticAt_snd rfl) rfl))
  let u := fun s => (γ s,p (γ s))
  let v := fun s => (γ s,(0:ℝ))
  have hu (s) (hs : s ∈ Icc 0 t) : GermFlow.Solution G 0 u s := by
    obtain ⟨hd,hm⟩ := hγ _ hs
    refine ⟨?_,hg _ hm (by simpa [u,he] using hm)⟩
    simpa only [G,u,he,Function.comp_def] using hd.prodMk (p.hasFDerivAt.comp_hasDerivAt _ hd)
  have hv (s) (hs : s ∈ Icc 0 t) : GermFlow.Solution G 0 v s := by
    obtain ⟨hd,hm⟩ := hγ _ hs
    obtain ⟨h₁,h₂⟩ := ht _ hm
    refine ⟨?_,hg _ hm h₁⟩
    simpa only [G,v,h₂] using hd.prodMk (hasDerivAt_const s (0:ℝ))
  have heq := GermFlow.Solution.unique hu hv (show u 0 = v 0 from Prod.ext rfl hz)
  exact congrArg Prod.snd (heq (right_mem_Icc.mpr hp.le))

namespace NormalProjection

variable {V : Plane → Plane} {U : Set Plane} {F : Plane → ℝ} (D : NormalProjection V U)
  {x y : Plane}

private theorem branch (h : FirstIntegral V U F) (l : ℝ →L[ℝ] Plane) {s : ℝ} (hs : l s ∈ D.K)
    (hzero : ∀ u, l u ∈ D.K → D.π (l u) = 0) : det (D.Y (l s)) (l 1) = 0 := by
  have he : ∀ᶠ u in 𝓝 s, (F ∘ D.π) (l u) = (F ∘ D.π) (l s) := by
    filter_upwards [l.continuous.continuousAt (D.openK.mem_nhds hs)] with u hu
    simp only [Function.comp_apply,hzero _ hu,hzero _ hs]
  have ht := (D.varying h).tangent (l.analyticAt s).contDiffAt hs he
  rwa [l.hasFDerivAt.hasDerivAt.deriv] at ht

theorem vertical (h : FirstIntegral V U F) {y : ℝ} (hy : (0,y) ∈ D.K) :
    (D.Y (0,y)).1 = 0 := by
  have hz := D.branch h (ContinuousLinearMap.inr ℝ ℝ ℝ) hy
    (fun _ hx => (D.divisor _ hx).mpr (.inl rfl))
  simpa [det] using hz

theorem horizontal (h : FirstIntegral V U F) (hc : D.crossing = true) {x : ℝ} (hx : (x,0) ∈ D.K) :
    (D.Y (x,0)).2 = 0 := by
  have hz := D.branch h (ContinuousLinearMap.inl ℝ ℝ ℝ) hx
    (fun _ hx => (D.divisor _ hx).mpr (.inr ⟨hc,rfl⟩))
  simpa [det] using hz

theorem invariant (h : FirstIntegral V U F) (hr : Runs D.Y D.K x y) (hx : D.π x ≠ 0) :
    D.π y ≠ 0 := by
  intro hy
  have ha : AnalyticOnNhd ℝ (-D.Y) D.K := fun _ hz => (D.analyticY _ hz).neg
  have hrev : Runs (-D.Y) D.K y x := Transport.run_neg hr
  apply hx
  apply (D.divisor _ hr.start).mpr
  rcases (D.divisor _ hr.stop).mp hy with hy | ⟨hc,hy⟩
  · left
    apply zero_forward ha (ContinuousLinearMap.fst ℝ ℝ ℝ) (fun z => (z.2,z.1.2))
      (fun _ => analyticAt_snd.prod (analyticAt_snd.comp analyticAt_fst)) (fun _ => rfl) _ hrev hy
    exact fun z hz => ⟨D.first _ hz,neg_eq_zero.mpr (D.vertical h (D.first _ hz))⟩
  right
  refine ⟨hc,?_⟩
  apply zero_forward ha (ContinuousLinearMap.snd ℝ ℝ ℝ) (fun z => (z.1.1,z.2))
    (fun _ => (analyticAt_fst.comp analyticAt_fst).prod analyticAt_snd) (fun _ => rfl) _ hrev hy
  exact fun z hz => ⟨D.second _ hz,neg_eq_zero.mpr (D.horizontal h hc (D.second _ hz))⟩

theorem elementary (h : FirstIntegral V U F) (hz : D.Y 0 = 0)
    (hi : ∀ᶠ x in 𝓝 0, D.Y x = 0 → x = 0)
    (hn : ∃ v, fderiv ℝ D.Y 0 (fderiv ℝ D.Y 0 v) ≠ 0) : Transport.Elementary D.Y := by
  have ht : ∀ᶠ y in 𝓝 (0:ℝ), (D.Y (0,y)).1 = 0 := by
    filter_upwards [Saddle.Axis.vertical (D.openK.mem_nhds D.base)] with y hy
    exact D.vertical h hy
  have hs := (D.varying h).classify D.base hz ht hi hn
  simpa only [add_zero] using hs.centered

end NormalProjection
end DulacOmin.Resolution
