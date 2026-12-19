module

public import PeriodIntrinsic.Field
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

@[expose] public section

/-!
# Pulling back a chart by a local extension
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Intrinsic

open scoped BigOperators

open SharpLN.LN SharpPeriods.Boxes SharpPeriods.Cycles Set Filter Stokes Forms

open scoped Topology

variable {a k m n u : ℕ} {x : RealSpace m} {S : Set (RealSpace m)}

theorem pullback_smooth {g : RealSpace m → RealSpace u} {η : Field n u}
    (hg : ContDiffAt ℝ 2 g x) (he : ContDiffAt ℝ 1 η (g x)) : ContDiffAt ℝ 1 (pullback g η) x := by
  have hl : ContDiff ℝ 1 (fun f : RealSpace m →L[ℝ] RealSpace u =>
      (ContinuousAlternatingMap.compContinuousLinearMapCLM f : Form n u ℂ →L[ℝ] Form n m ℂ)) := by
    rw [← contDiffOn_univ]
    exact (ContinuousAlternatingMap.cpolynomialOn_compContinuousLinearMapCLM _).contDiffOn
  have hd : ContDiffAt ℝ 1 (fderiv ℝ g) x := hg.fderiv_right (by norm_num)
  exact (hl.contDiffAt.comp x hd).clm_apply (he.comp x (hg.of_le (by norm_num)))

theorem pullback_comp {f : RealSpace k → RealSpace m} {g : RealSpace m → RealSpace u}
    {η : Field n u} {z : RealSpace k} (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g (f z)) :
    pullback f (pullback g η) z = pullback (g ∘ f) η z := by
  unfold pullback
  rw [fderiv_comp z hg hf]
  rfl

theorem pullback_congr {g h : RealSpace m → RealSpace u} {η : Field n u}
    (he : g =ᶠ[𝓝 x] h) : pullback g η x = pullback h η x := by
  unfold pullback
  rw [he.self_of_nhds,he.fderiv_eq]

namespace Chart

variable (A : Chart a n m) (t : RealSpace a)

/-- Only agreement on the fiber is needed. Its ambient extension can
change at every point. -/
structure Extension (S : Set (RealSpace m)) (x : RealSpace m) where
  lift : RealSpace m → RealSpace A.width
  smooth : ContDiffAt ℝ 2 lift x
  agrees : ∀ᶠ y in 𝓝 x, y ∈ S → y ∈ A.patch t ∧ lift y = A.surface t y

def Extension.ambient {A : Chart a n m} {t : RealSpace a} (g : A.Extension t S x) :=
  pullback g.lift A.field

theorem Extension.regular {A : Chart a n m} {t : RealSpace a} (g : A.Extension t S x) :
    ContDiffAt ℝ 1 g.ambient x := pullback_smooth g.smooth A.smooth.contDiffAt

end Chart

end SharpPeriods.Intrinsic
