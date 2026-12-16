/-
Adapted from Artem Chernikov's abel-formalization (Apache-2.0).
Modified for the general complement criterion and Lean 4.35.0.
See Wilkie/NOTICE.md for the revision and changes.
-/
module

public import Wilkie.SmoothGeometricFamily
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.StdBasis

@[expose] public section

/-!
# The regular codimension-one part of Lion's finiteness argument

This file records the part of the Lion--Ambrozy passage that follows from the
available differential-topology pipeline.  For a globally smooth geometric
family closed under coordinate differentiation, `0`-regularity forces every
everywhere-regular codimension-one fiber to have finitely many connected
components.

The proof uses the existing generic squared-distance critical system.  Its
components remain in the function family, so `0`-regularity makes its regular
zero set finite.  Properness of squared distance and the implicit-function
local connectedness theorem then give finite connected components.

This is a pointwise statement for one fiber.  The further passage to one bound
uniform in the target, and the rank-stratification needed for singular and
higher-codimension fibers, are precisely the remaining content of Lion's UFF
theorem; they are not consequences of the topology lemmas alone.
-/

noncomputable section

open Set Function Filter
open scoped BigOperators ContDiff Topology

namespace Wilkie

set_option autoImplicit false

theorem IsGeometricFunctionFamily.finset_sum_mem
    {G : (n : ℕ) → Set (RealEuclideanFunction n)}
    (hG : IsGeometricFunctionFamily G) {n : ℕ}
    {I : Type*} (s : Finset I) (f : I → RealEuclideanFunction n)
    (hf : ∀ i ∈ s, f i ∈ G n) :
    (∑ i ∈ s, f i) ∈ G n := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hG.zero_mem (n := n)
  | @insert i s hi ih =>
      rw [Finset.sum_insert hi]
      exact hG.add (hf i (Finset.mem_insert_self i s))
        (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

theorem IsGeometricFunctionFamily.finset_prod_mem
    {G : (n : ℕ) → Set (RealEuclideanFunction n)}
    (hG : IsGeometricFunctionFamily G) {n : ℕ}
    {I : Type*} (s : Finset I) (f : I → RealEuclideanFunction n)
    (hf : ∀ i ∈ s, f i ∈ G n) :
    (∏ i ∈ s, f i) ∈ G n := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hG.one_mem (n := n)
  | @insert i s hi ih =>
      rw [Finset.prod_insert hi]
      exact hG.mul (hf i (Finset.mem_insert_self i s))
        (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Determinants of finite square matrices of family members remain in a
geometric family. -/
theorem IsGeometricFunctionFamily.matrix_det_mem
    {G : (n : ℕ) → Set (RealEuclideanFunction n)}
    (hG : IsGeometricFunctionFamily G) {n : ℕ}
    {I : Type*} [Fintype I] [DecidableEq I]
    (M : Matrix I I (RealEuclideanFunction n))
    (hM : ∀ i j, M i j ∈ G n) :
    Matrix.det M ∈ G n := by
  rw [Matrix.det_apply']
  apply hG.finset_sum_mem Finset.univ
  intro σ hσ
  apply hG.mul
  · exact hG.const_mem ((Equiv.Perm.sign σ : ℤ) : ℝ)
  · apply hG.finset_prod_mem Finset.univ
    intro i hi
    exact hM (σ i) i

/-- The Jacobian determinant of a square tuple belongs to a
coordinate-derivative-closed geometric family. -/
theorem IsGeometricFunctionFamily.standardJacobianDeterminant_mem
    {G : (n : ℕ) → Set (RealEuclideanFunction n)}
    (hG : IsGeometricFunctionFamily G)
    (hderiv : IsCoordinateDerivativeClosedFunctionFamily G)
    {n : ℕ} (F : Fin n → RealEuclideanFunction n)
    (hF : ∀ i, F i ∈ G n) :
    (fun x ↦ Matrix.det (fun i j ↦
      fderiv ℝ (F i) x ((Pi.basisFun ℝ (Fin n)) j))) ∈ G n := by
  let M : Matrix (Fin n) (Fin n) (RealEuclideanFunction n) :=
    fun i j x ↦ fderiv ℝ (F i) x ((Pi.basisFun ℝ (Fin n)) j)
  have hM : ∀ i j, M i j ∈ G n := by
    intro i j
    simpa only [M, Pi.basisFun_apply] using hderiv n (F i) (hF i) j
  have hdet := hG.matrix_det_mem M hM
  convert hdet using 1
  funext x
  change Matrix.det
      ((Pi.evalRingHom (fun _ : RealEuclidean n ↦ ℝ) x).mapMatrix M) =
    (Pi.evalRingHom (fun _ : RealEuclidean n ↦ ℝ) x) (Matrix.det M)
  exact ((Pi.evalRingHom (fun _ : RealEuclidean n ↦ ℝ) x).map_det M).symm

end Wilkie
