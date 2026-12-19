module

public import PeriodStokes.Stable
public import PeriodStokes.Pullback
public import PeriodStokes.Restriction

@[expose] public section

/-!
# Stokes for continuous semialgebraic simplices
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Stokes

open SharpLN.LN Set MeasureTheory Cycles Volumes Filter
open scoped Topology

open Boxes

variable {k n m d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {g : RealSpace k → RealSpace m}

theorem eventually_in (h : ContinuousOn g (simplex k)) {U : Set (RealSpace m)}
    (hu : IsOpen U) (hw : MapsTo g (simplex k) U) :
    ∀ᶠ t : ℝ in atTop, MapsTo (Regularize.map h t) (simplex k) U := by
  obtain ⟨δ,hd,hh⟩ := ((compact_simplex k).image_of_continuousOn h).exists_cthickening_subset_open
    hu hw.image_subset
  filter_upwards [Regularize.close h hd] with t ht x hx
  apply hh
  exact Metric.mem_cthickening_of_dist_le _ _ _ _ (mem_image_of_mem _ hx)
    (by simpa only [dist_eq_norm] using ht x hx)

theorem tendsto_pre (hg : Signs (mapGraph (simplex k) g) d) (h : ContinuousOn g (simplex k))
    {ω : RealSpace m → Form n m E} {U : Set (RealSpace m)}
    (hu : IsOpen U) (hm : MapsTo g (simplex k) U) (hw : ∀ y ∈ U, ContinuousAt ω y)
    {u : RealSpace n → RealSpace k} (hc : ContinuousOn u (simplex n))
    (hs : MapsTo u (simplex n) (simplex k)) (hp : PolyMap (fun z : RealSpace (n+m) => u (initial z)) 1) :
    Tendsto (fun t => simplexIntegral (Regularize.map h t ∘ u) ω) atTop (𝓝 (simplexIntegral (g ∘ u) ω)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have hω : ∀ y ∈ (g ∘ u) '' simplex n, ContinuousAt ω y := by
    rintro _ ⟨x,hx,rfl⟩
    exact hw _ (hm (hs hx))
  obtain ⟨δ,hd,hδ⟩ := integral_stable (simplex_pre hg hs hp) (compact_simplex n)
    (h.comp hc hs) hω (n+1+Regularize.budget k m d) he
  filter_upwards [eventually_in h hu hm,Regularize.close h hd,eventually_gt_atTop 0] with t ht ht' hpos
  rw [dist_eq_norm]
  refine hδ _ (simplex_pre (Regularize.signs hg h t) (fun _ _ => mem_univ _) hp)
    ((regular_map h hpos).1.continuous.comp_continuousOn hc) ?_ (fun _ hx => ht' _ (hs hx))
  rintro _ ⟨x,hx,rfl⟩
  exact (hw _ (ht (hs hx))).continuousWithinAt

variable [FiniteDimensional ℝ E]

/-- Stokes' theorem for an arbitrary continuous semialgebraic
map from a closed simplex. No smoothness of the parametrization,
including at its boundary, is assumed. -/
theorem simplex_stokes {f : RealSpace (n+1) → RealSpace m} {ω : RealSpace m → Form n m E}
    (hg : Signs (mapGraph (simplex (n+1)) f) d) (hf : ContinuousOn f (simplex (n+1)))
    (hw : ∀ x ∈ simplex (n+1), ContDiffAt ℝ 1 ω (f x)) :
    simplexIntegral f (extDeriv ω) = simplexIntegral (f ∘ top 0) ω -
      ∑ i : Fin (n+1), sign i • simplexIntegral (f ∘ bottom i) ω := by
  let U := {y | ContDiffAt ℝ 1 ω y}
  have hU : IsOpen U := isOpen_iff_mem_nhds.mpr (fun y (hy : ContDiffAt ℝ 1 ω y) =>
    hy.eventually (by simp))
  have hm : MapsTo f (simplex (n+1)) U := hw
  have hc : ∀ y ∈ U, ContinuousAt ω y := fun y (hy : ContDiffAt ℝ 1 ω y) => hy.continuousAt
  have h₁ := tendsto_pre hg hf hU hm (fun y (hy : ContDiffAt ℝ 1 ω y) => continuousAt_ext hy)
    (u := id) continuous_id.continuousOn (fun _ hx => hx) ((Copy.left (n+1) m).poly le_rfl)
  have h₂ := tendsto_pre hg hf hU hm hc (fun x _ => (top_derivative 0 x).continuousAt.continuousWithinAt)
    (top_mem 0) (top_poly 0)
  have h₃ (i : Fin (n+1)) := tendsto_pre hg hf hU hm hc
    (fun x _ => (bottom_derivative i x).continuousAt.continuousWithinAt) (bottom_mem i) (bottom_poly i)
  have h₄ := h₂.sub (tendsto_finsetSum Finset.univ (fun i _ => (h₃ i).const_smul (sign i)))
  refine tendsto_nhds_unique h₁ (h₄.congr' ?_)
  filter_upwards [eventually_gt_atTop 0,eventually_in hf hU hm] with t ht ht'
  obtain ⟨hd,K,hl⟩ := regular_map hf ht
  exact (smooth_stokes (Regularize.signs hg hf t) hd hl ht').symm

end SharpPeriods.Stokes
