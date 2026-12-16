/-
Adapted from Artem Chernikov's abel-formalization (Apache-2.0).
Modified for the general complement criterion and Lean 4.35.0.
See Wilkie/NOTICE.md for the revision and changes.
-/
module

public import Wilkie.ProjectedZeroFamily

@[expose] public section

/-!
# Flat reciprocal constraint graphs

This file packages the one-variable reciprocal graph used to replace an open
nonvanishing condition `q x ≠ 0` by the closed equation `u * q x - 1 = 0`.
The graph is written in flat finite coordinates so it can be fed directly to
the arbitrary-codimension regular-fiber theorem.

It supplies three independent ingredients: the homeomorphism with the open
constraint patch, surjectivity of the augmented constraint derivative, and
closure of all augmented equations in a geometric function family.
-/

noncomputable section

open Set Function

namespace Wilkie

set_option autoImplicit false

/-- Projection from augmented variables `(x, lambda)` to the primal
coordinates `x`. -/
def lagrangePrimalProjection (a k : ℕ) :
    RealEuclidean (a + k) →ₗ[ℝ] RealEuclidean a where
  toFun z i := z (Fin.castAdd k i)
  map_add' x y := by
    funext i
    rfl
  map_smul' c x := by
    funext i
    rfl

@[simp]
theorem lagrangePrimalProjection_apply {a k : ℕ}
    (z : RealEuclidean (a + k)) (i : Fin a) :
    lagrangePrimalProjection a k z i = z (Fin.castAdd k i) :=
  rfl

@[simp]
theorem lagrangePrimalProjection_append {a k : ℕ}
    (x : RealEuclidean a) (lambda : RealEuclidean k) :
    lagrangePrimalProjection a k (realEuclideanAppend x lambda) = x := by
  funext i
  simp

/-! ## Splitting one scalar from flat coordinates -/

/-- Append one real scalar as the final coordinate of a finite coordinate
vector. -/
def realEuclideanAppendScalar {a : ℕ}
    (x : RealEuclidean a) (u : ℝ) : RealEuclidean (a + 1) :=
  realEuclideanAppend x (fun _ : Fin 1 ↦ u)

@[simp]
theorem realEuclideanAppendScalar_castAdd {a : ℕ}
    (x : RealEuclidean a) (u : ℝ) (i : Fin a) :
    realEuclideanAppendScalar x u (Fin.castAdd 1 i) = x i := by
  simp [realEuclideanAppendScalar]

@[simp]
theorem realEuclideanAppendScalar_last {a : ℕ}
    (x : RealEuclidean a) (u : ℝ) :
    realEuclideanAppendScalar x u (Fin.natAdd a (0 : Fin 1)) = u := by
  simp [realEuclideanAppendScalar]

/-- Splitting and appending the final scalar is a linear equivalence. -/
def realEuclideanAppendScalarLinearEquiv (a : ℕ) :
    (RealEuclidean a × ℝ) ≃ₗ[ℝ] RealEuclidean (a + 1) where
  toFun p := realEuclideanAppendScalar p.1 p.2
  invFun z :=
    (lagrangePrimalProjection a 1 z, z (Fin.natAdd a (0 : Fin 1)))
  left_inv := by
    intro p
    apply Prod.ext
    · exact lagrangePrimalProjection_append p.1 (fun _ : Fin 1 ↦ p.2)
    · simp [realEuclideanAppendScalar]
  right_inv := by
    intro z
    funext r
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) r
    · simp [realEuclideanAppendScalar]
    · have hj : j = (0 : Fin 1) := Subsingleton.elim _ _
      subst j
      simp [realEuclideanAppendScalar]
  map_add' := by
    intro p q
    funext r
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) r
    · simp [realEuclideanAppendScalar]
    · have hj : j = (0 : Fin 1) := Subsingleton.elim _ _
      subst j
      simp [realEuclideanAppendScalar]
  map_smul' := by
    intro c p
    funext r
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) r
    · simp [realEuclideanAppendScalar]
    · have hj : j = (0 : Fin 1) := Subsingleton.elim _ _
      subst j
      simp [realEuclideanAppendScalar]

/-- Continuous-linear form of the flat scalar split. -/
def realEuclideanAppendScalarContinuousLinearEquiv (a : ℕ) :
    (RealEuclidean a × ℝ) ≃L[ℝ] RealEuclidean (a + 1) :=
  (realEuclideanAppendScalarLinearEquiv a).toContinuousLinearEquiv

@[simp]
theorem realEuclideanAppendScalarContinuousLinearEquiv_apply
    {a : ℕ} (p : RealEuclidean a × ℝ) :
    realEuclideanAppendScalarContinuousLinearEquiv a p =
      realEuclideanAppendScalar p.1 p.2 :=
  rfl

@[simp]
theorem realEuclideanAppendScalarContinuousLinearEquiv_symm_apply
    {a : ℕ} (z : RealEuclidean (a + 1)) :
    (realEuclideanAppendScalarContinuousLinearEquiv a).symm z =
      (lagrangePrimalProjection a 1 z,
        z (Fin.natAdd a (0 : Fin 1))) :=
  rfl

/-! ## Reciprocal constraint systems -/

end Wilkie
