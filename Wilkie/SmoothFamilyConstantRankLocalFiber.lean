/-
Adapted from Artem Chernikov's abel-formalization (Apache-2.0).
Modified for the general complement criterion and Lean 4.35.0.
See Wilkie/NOTICE.md for the revision and changes.
-/
module

public import Wilkie.SmoothFamilyRankStratumLocalFiber
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Convex.PathConnected

@[expose] public section

/-!
# Local fibers under a finite-dimensional constant-rank bound

A nonzero selected `k × k` Jacobian minor makes the selected output map a
submersion.  If the full derivative has rank at most `k` throughout a
neighborhood, rank-nullity identifies the kernel of the full derivative with
the kernel of the selected derivative.  In an implicit-function chart, the
full map therefore has zero derivative in every vertical direction.  On a
small convex chart ball it is constant on each selected-output fiber.

This is a local statement under a neighborhood rank bound.  It does not claim
that an unqualified rank locus is a manifold.
-/

noncomputable section

open Set Function Filter
open scoped ContDiff Topology

namespace Wilkie

set_option autoImplicit false

/-- The continuous linear map selecting the output coordinates indexed by
`rows`. -/
def selectedOutputLinearMap {b k : ℕ} (rows : Fin k ↪ Fin b) :
    RealEuclidean b →L[ℝ] RealEuclidean k :=
  ContinuousLinearMap.pi fun i ↦
    ContinuousLinearMap.proj (R := ℝ) (rows i)

@[simp]
theorem selectedOutputLinearMap_apply {b k : ℕ}
    (rows : Fin k ↪ Fin b) (v : RealEuclidean b) (i : Fin k) :
    selectedOutputLinearMap rows v i = v (rows i) := by
  rfl

/-- Selecting output coordinates commutes with taking the Fréchet derivative. -/
theorem fderiv_selectedOutputMap_eq_comp {a b k : ℕ}
    {g : RealEuclidean a → RealEuclidean b} {y : RealEuclidean a}
    (hg : DifferentiableAt ℝ g y) (rows : Fin k ↪ Fin b) :
    fderiv ℝ (selectedOutputMap g rows) y =
      (selectedOutputLinearMap rows).comp (fderiv ℝ g y) := by
  have h := (selectedOutputLinearMap rows).hasFDerivAt.comp y hg.hasFDerivAt
  exact h.fderiv

/-- Under surjectivity of the selected derivative and the matching upper-rank
bound for the full derivative, the two kernels agree.  The proof is pure
finite-dimensional rank-nullity and includes `k = 0`. -/
theorem ker_fderiv_eq_ker_fderiv_selectedOutputMap_of_rank_le
    {a b k : ℕ} {g : RealEuclidean a → RealEuclidean b}
    {y : RealEuclidean a} (hg : DifferentiableAt ℝ g y)
    (rows : Fin k ↪ Fin b)
    (hsurj : Function.Surjective
      (fderiv ℝ (selectedOutputMap g rows) y))
    (hrank : Module.finrank ℝ
      (LinearMap.range (fderiv ℝ g y).toLinearMap) ≤ k) :
    LinearMap.ker (fderiv ℝ g y).toLinearMap =
      LinearMap.ker
        (fderiv ℝ (selectedOutputMap g rows) y).toLinearMap := by
  let full := (fderiv ℝ g y).toLinearMap
  let selected :=
    (fderiv ℝ (selectedOutputMap g rows) y).toLinearMap
  have hcomp : fderiv ℝ (selectedOutputMap g rows) y =
      (selectedOutputLinearMap rows).comp (fderiv ℝ g y) :=
    fderiv_selectedOutputMap_eq_comp hg rows
  have hle : LinearMap.ker full ≤ LinearMap.ker selected := by
    intro v hv
    rw [LinearMap.mem_ker] at hv ⊢
    change fderiv ℝ (selectedOutputMap g rows) y v = 0
    rw [hcomp, ContinuousLinearMap.comp_apply]
    change selectedOutputLinearMap rows (full v) = 0
    rw [hv, map_zero]
  have hrangeSelected : Module.finrank ℝ (LinearMap.range selected) = k := by
    have htop : LinearMap.range selected = ⊤ :=
      LinearMap.range_eq_top.mpr hsurj
    rw [htop, finrank_top, Module.finrank_fin_fun]
  have hrankFull : Module.finrank ℝ (LinearMap.range full) ≤ k := by
    exact hrank
  have hfullNullity := full.finrank_range_add_finrank_ker
  have hselectedNullity := selected.finrank_range_add_finrank_ker
  have hkerFinrank :
      Module.finrank ℝ (LinearMap.ker selected) ≤
        Module.finrank ℝ (LinearMap.ker full) := by
    omega
  exact Submodule.eq_of_le_of_finrank_le hle hkerFinrank

/-- A `C¹` map has continuous square Jacobian minors. -/
theorem continuous_standardJacobianMinor_of_contDiff_one
    {a b k : ℕ} {g : RealEuclidean a → RealEuclidean b}
    (hg : ContDiff ℝ 1 g) (rows : Fin k ↪ Fin b)
    (cols : Fin k ↪ Fin a) :
    Continuous (standardJacobianMinor g rows cols) := by
  change Continuous fun y ↦
    ((standardRectangularJacobian g y).submatrix rows cols).det
  apply Continuous.matrix_det
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  change Continuous fun y ↦
    fderiv ℝ (fun z ↦ g z (rows i)) y
      ((Pi.basisFun ℝ (Fin a)) (cols j))
  exact ((contDiff_pi.mp hg (rows i)).continuous_fderiv one_ne_zero).clm_apply
    continuous_const

end Wilkie
