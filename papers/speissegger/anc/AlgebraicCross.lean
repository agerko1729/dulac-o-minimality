module

public import GlobalReturn

@[expose] public section
noncomputable section
open Set DulacOmin
namespace Speissegger.AlgebraicSections
open Question
open FamilyQuestion (fibre Given Names)
set_option autoImplicit false

open Sphere (chartField paint read visible)
open Filter Topology MeasureTheory
open Dulac (det)
variable {X : Space → Space} {n m : Space} {C : Set Space} {S : Set Plane}

theorem curved_thin {I : Set ℝ} {γ : ℝ → Space} (hγ : ∀ t ∈ I, DifferentiableAt ℝ γ t)
    (hs : ∀ t ∈ I, γ t ∈ sphere) : SphereCycles.Thin (γ '' I) := by
  let D := {t ∈ I | γ t ≠ Sphere.north}
  let f := Sphere.project ∘ γ
  have hf : volume (f '' D) = 0 := Sphere.planar_curve_null fun t ht =>
    (Sphere.project_deriv (hγ t ht.1).hasDerivAt (hs t ht.1) ht.2).differentiableAt
  have hi : Sphere.embed ⁻¹' (γ '' I) ⊆ f '' D := by
    rintro z ⟨t,ht,he⟩
    exact ⟨t,⟨ht,fun hn => Sphere.embed_ne z (he.symm.trans hn)⟩,
      by simp only [f,Function.comp_apply,he,Sphere.project_embed]⟩
  apply eq_empty_iff_forall_notMem.mpr
  intro z hz
  exact (isOpen_interior.measure_pos volume ⟨z,hz⟩).ne' (measure_mono_null (interior_subset.trans hi) hf)

theorem det_back (L : Plane →L[ℝ] Plane) {x y : Plane}
    (h : det (L x) (L y) ≠ 0) : det x y ≠ 0 := by
  have he (z : Plane) : L z = z.1 • L (1,0) + z.2 • L (0,1) := by
    rw [← map_smul,← map_smul,← map_add]
    congr 1
    ext <;> simp
  have hd : det (L x) (L y) = det x y * det (L (1,0)) (L (0,1)) := by
    rw [he x,he y]
    dsimp [det]
    ring
  rw [hd] at h
  exact left_ne_zero_of_mul h

theorem paint_analytic (n : Space) (x : Plane) : AnalyticAt ℝ (paint n) x :=
  Sphere.analytic_reflect analyticAt_const (Sphere.analytic_embed analyticAt_id)

theorem change_chart (hn : n ∈ sphere) (hm : m ∈ sphere) (ht : Sphere.Tangent X)
    {f : ℝ → Plane} {t : ℝ} (ha : AnalyticAt ℝ f t) (hv : paint n (f t) ∈ visible m)
    (hdet : det (chartField n X (f t)) (deriv f t) ≠ 0) :
    let g := read m ∘ paint n ∘ f
    AnalyticAt ℝ g t ∧ det (chartField m X (g t)) (deriv g t) ≠ 0 := by
  let p := paint n ∘ f
  let g := read m ∘ p
  have hp : AnalyticAt ℝ p t := (paint_analytic n _).comp ha
  have hg : AnalyticAt ℝ g t := (Sphere.analytic_read hm hv).comp_of_eq hp rfl
  let H := read n ∘ paint m
  have he : paint m (g t) = p t := Sphere.paint_read hm hv
  have hv' : paint m (g t) ∈ visible n := he.symm ▸ Sphere.paint_visible hn _
  have hH : AnalyticAt ℝ H (g t) := (Sphere.analytic_read hn hv').comp (paint_analytic m _)
  let L := fderiv ℝ H (g t)
  have hL : HasFDerivAt H L (g t) := hH.differentiableAt.hasFDerivAt
  have hi : H ∘ g =ᶠ[𝓝 t] f := by
    filter_upwards [hp.continuousAt.eventually_ne (show p t ≠ pole m from hv.2)] with u hu
    exact (congrArg (read n) (Sphere.paint_read hm ⟨(Sphere.paint_visible hn _).1,hu⟩)).trans
      (Sphere.read_paint hn _)
  have h₁ : L (deriv g t) = deriv f t :=
    (hL.comp_hasDerivAt t hg.differentiableAt.hasDerivAt).unique (ha.differentiableAt.hasDerivAt.congr_of_eventuallyEq hi)
  let v := chartField m X (g t)
  let γ := fun s : ℝ => s • v + g t
  have h₀ : γ 0 = g t := by simp [γ]
  have hd : HasDerivAt γ (chartField m X (γ 0)) 0 := by
    rw [h₀]
    exact (((hasDerivAt_id' (0:ℝ)).smul_const v).add_const (g t)).congr_deriv (one_smul ℝ v)
  have hh := Sphere.read_deriv hn (Sphere.paint_deriv hm ht hd) (show paint m (γ 0) ∈ visible n by rwa [h₀])
  have h₂ : L v = chartField n X (f t) := by
    rw [← h₀] at hL
    have hj := (hL.comp_hasDerivAt 0 hd).unique hh
    change L (chartField m X (γ 0)) = chartField n X (read n (paint m (γ 0))) at hj
    rw [h₀,he,show p t = paint n (f t) from rfl,Sphere.read_paint hn] at hj
    exact hj
  refine ⟨hg,det_back L (x := v) (y := deriv g t) ?_⟩
  rwa [h₁,h₂]

/-- The pole of a second chart avoids both the entire orbit and the
section. It is needed only for the proof of single crossing. -/
theorem single (hn : n ∈ sphere) (ht : Sphere.Tangent X)
    (hr : ∀ m ∈ sphere, ContDiff ℝ 1 (chartField m X))
    (hS : Cycles.Section (chartField n X) S) (hc : SphereCycles.Orbit X C) :
    (C ∩ paint n '' S).Subsingleton := by
  obtain ⟨I,f,_,hi,ha,_,rfl,hd⟩ := hS
  let p := paint n ∘ f
  have hp := curved_thin (I := I) (γ := p) (fun t h => ((paint_analytic n _).comp (ha t h)).differentiableAt)
    (fun _ _ => (Sphere.paint_visible hn _).1)
  obtain ⟨m,hm,hm'⟩ := (hc.thin.union hc.1.isCompact.isClosed hp).miss
  have hh : pole m ∉ C := fun h => hm' (.inl h)
  let g := read m ∘ p
  have hg (t) (h : t ∈ I) : AnalyticAt ℝ g t ∧ det (chartField m X (g t)) (deriv g t) ≠ 0 :=
    change_chart hn hm ht (ha t h) ⟨(Sphere.paint_visible hn _).1,fun he => hm' (.inr ⟨t,h,he⟩)⟩ (hd t h).2
  have ho : ((read m '' C) ∩ (g '' I)).Subsingleton :=
    (hc.read hm hh).one_crossing_image (hr m hm) hi (fun t h => (hg t h).1.differentiableAt.hasDerivAt)
      (fun t h => (hg t h).1.deriv.continuousAt.continuousWithinAt) (fun t h => (hg t h).2)
  have hs (x) (hx : x ∈ C ∩ paint n '' (f '' I)) : read m x ∈ (read m '' C) ∩ (g '' I) := by
    obtain ⟨hx,_,⟨t,ht',rfl⟩,rfl⟩ := hx
    exact ⟨mem_image_of_mem _ hx,t,ht',rfl⟩
  intro x hx y hy
  exact (Sphere.paint_read hm (hc.visible hh hx.1)).symm.trans
    ((congrArg (paint m) (ho (hs x hx) (hs y hy))).trans (Sphere.paint_read hm (hc.visible hh hy.1)))

end Speissegger.AlgebraicSections


