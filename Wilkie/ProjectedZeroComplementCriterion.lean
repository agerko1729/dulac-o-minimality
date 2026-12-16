/-
Adapted from Artem Chernikov's abel-formalization (Apache-2.0).
Modified for the general complement criterion and Lean 4.35.0.
See Wilkie/NOTICE.md for the revision and changes.
-/
module

public import Wilkie.ProjectedZeroMatrixSections
public import Wilkie.ProjectedZeroPolynomialSigns
public import Wilkie.ProjectedZeroFirstOrderBridge
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Projection

@[expose] public section

/-!
# Projected-zero inputs to the theorem of the complement

This file assembles the parts of the Karpinski--Macintyre/Wilkie route that
follow from mathlib and the project's existing projected-zero results.

It proves the missing passage from matrix sections to arbitrary affine
subspaces (the literal W5 condition), packages W1--W6 and the all-orders DC
condition, and gives a first-order endpoint for the ambient o-minimal closure
produced by a theorem of the complement.

The ambient closure is intentionally not identified with the original class
of projected zero sets.  The cited complement theorem proves closure under
complement only in that ambient Charbonnel closure; obtaining
`HasProjectedZeroComplements G` requires the additional reflection property
made explicit at the end of this file.
-/

noncomputable section

open Set Function
open scoped BigOperators

namespace Wilkie

set_option autoImplicit false

def flatSquareMatrixOfLinearMap {n : ℕ}
    (L : RealEuclidean n →ₗ[ℝ] RealEuclidean n) : FlatSquareMatrix n :=
  fun k ↦
    let ij := finProdFinEquiv.symm k
    L (Pi.single ij.2 1) ij.1

@[simp]
theorem flatSquareMatrixEntry_ofLinearMap {n : ℕ}
    (L : RealEuclidean n →ₗ[ℝ] RealEuclidean n) (i j : Fin n) :
    flatSquareMatrixEntry (flatSquareMatrixOfLinearMap L) i j =
      L (Pi.single j 1) i := by
  simp [flatSquareMatrixEntry, flatSquareMatrixOfLinearMap]

theorem flatSquareMatrixMulVec_ofLinearMap {n : ℕ}
    (L : RealEuclidean n →ₗ[ℝ] RealEuclidean n)
    (x : RealEuclidean n) :
    flatSquareMatrixMulVec (flatSquareMatrixOfLinearMap L) x = L x := by
  funext i
  rw [← Finset.univ_sum_single x]
  simp only [map_sum, Finset.sum_apply, flatSquareMatrixMulVec,
    flatSquareMatrixEntry_ofLinearMap]
  apply Finset.sum_congr rfl
  intro j _
  have hsingle : Pi.single j (x j) = x j • Pi.single j (1 : ℝ) := by
    ext k
    by_cases hkj : k = j
    · simp [hkj]
    · simp [hkj]
  rw [hsingle]
  simp [mul_comm]

/-- Every affine subspace of a positive-dimensional coordinate space is the
solution set of one square matrix equation.  Allowing dependent and zero rows
lets a square matrix encode affine subspaces of every codimension. -/
theorem exists_flatSquareMatrix_eq_affineSubspace {n : ℕ} (hn : 0 < n)
    (V : AffineSubspace ℝ (RealEuclidean n)) :
    ∃ (M : FlatSquareMatrix n) (b : RealEuclidean n),
      {x | flatSquareMatrixMulVec M x = b} = (V : Set (RealEuclidean n)) := by
  rcases V.eq_bot_or_nonempty with hV | ⟨p, hp⟩
  · subst V
    let i : Fin n := ⟨0, hn⟩
    refine ⟨0, Pi.single i 1, ?_⟩
    ext x
    change flatSquareMatrixMulVec 0 x = Pi.single i 1 ↔ False
    constructor
    · intro h
      have hi := congrFun h i
      simp [flatSquareMatrixMulVec, flatSquareMatrixEntry, i] at hi
    · exact False.elim
  · let S : Submodule ℝ (RealEuclidean n) := V.direction
    obtain ⟨T, hST⟩ := S.exists_isCompl
    let L : RealEuclidean n →ₗ[ℝ] RealEuclidean n :=
      T.projection S hST.symm
    refine ⟨flatSquareMatrixOfLinearMap L, L p, ?_⟩
    ext x
    rw [Set.mem_ofPred_eq, flatSquareMatrixMulVec_ofLinearMap]
    have hker : LinearMap.ker L = S := by
      exact Submodule.ker_projection hST.symm
    rw [← sub_eq_zero, ← map_sub, ← LinearMap.mem_ker, hker]
    exact AffineSubspace.vsub_right_mem_direction_iff_mem hp x

/-- The matrix-section form already proved from UFF implies the literal W5
bound over every affine subspace. -/
theorem IsProjectedZeroSet.exists_affineSubspace_component_bound
    {G : (n : ℕ) → Set (RealEuclideanFunction n)}
    (hG : IsGeometricFunctionFamily G)
    (hUFF : HasUniformFiberFiniteness G)
    {n : ℕ} (hn : 0 < n) {A : Set (RealEuclidean n)}
    (hA : IsProjectedZeroSet G A) :
    ∃ N : ℕ, ∀ V : AffineSubspace ℝ (RealEuclidean n),
      ENat.card (ConnectedComponents
        ((A ∩ (V : Set (RealEuclidean n))) : Set (RealEuclidean n))) ≤ N := by
  obtain ⟨N, hN⟩ := hA.exists_matrixSection_component_bound hG hUFF
  refine ⟨N, fun V ↦ ?_⟩
  obtain ⟨M, b, hV⟩ := exists_flatSquareMatrix_eq_affineSubspace hn V
  rw [← hV]
  exact hN M b

/-! ## W1--W6 and DC certificates -/

/-- The literal affine-section form of condition W5 for projected zero sets.
The positivity restriction matches the manuscript, whose set families start
in dimension one. -/
def HasProjectedZeroAffineSectionBounds
    (G : (n : ℕ) → Set (RealEuclideanFunction n)) : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ A : Set (RealEuclidean n),
    IsProjectedZeroSet G A →
      ∃ N : ℕ, ∀ V : AffineSubspace ℝ (RealEuclidean n),
        ENat.card (ConnectedComponents
          ((A ∩ (V : Set (RealEuclidean n))) : Set (RealEuclidean n))) ≤ N

/-- The DC^N-for-all-N certificate used by the complement theorem.  This is
slightly stronger than the source definition: one fixed globally smooth
family member represents the set at every differentiability order. -/
def HasProjectedZeroDCAllOrders
    (G : (n : ℕ) → Set (RealEuclideanFunction n)) : Prop :=
  ∀ (n : ℕ) (A : Set (RealEuclidean n)), IsProjectedZeroSet G A →
    ∃ (q : ℕ) (f : RealEuclideanFunction (n + q)),
      f ∈ G (n + q) ∧
      (∀ N : ℕ, ContDiff ℝ N f) ∧
      IsProjectedZeroSet G (realEuclideanGraph f) ∧
      A = {x | ∃ z : RealEuclidean q,
        f (realEuclideanAppend x z) = 0}

/-- All mathlib-level hypotheses of the Karpinski--Macintyre/Wilkie route for
the projected-zero family.  `w2_polynomialSign` is the explicit polynomial
sign normal form available in this development; it is the exact syntax used
by the manuscript's elementary semialgebraic argument.  W4 is strengthened
from coordinate permutations to arbitrary linear equivalences. -/
structure ProjectedZeroWeakStructureCertificate
    (G : (n : ℕ) → Set (RealEuclideanFunction n)) : Prop where
  w1_inter : ∀ {n : ℕ} {A B : Set (RealEuclidean n)},
    IsProjectedZeroSet G A → IsProjectedZeroSet G B →
      IsProjectedZeroSet G (A ∩ B)
  w2_polynomialSign : ∀ {n : ℕ} {A : Set (RealEuclidean n)},
    PolynomialSignConstructible n A → IsProjectedZeroSet G A
  w3_prod : ∀ {n m : ℕ} {A : Set (RealEuclidean n)}
    {B : Set (RealEuclidean m)},
    IsProjectedZeroSet G A → IsProjectedZeroSet G B →
      IsProjectedZeroSet G (realEuclideanSetProduct A B)
  w4_linearEquiv : ∀ {n : ℕ} {A : Set (RealEuclidean n)},
    IsProjectedZeroSet G A →
      ∀ e : RealEuclidean n ≃ₗ[ℝ] RealEuclidean n,
        IsProjectedZeroSet G (e '' A)
  w5_affineSections : HasProjectedZeroAffineSectionBounds G
  w6_closedLift : ∀ {n : ℕ} {A : Set (RealEuclidean n)},
    IsProjectedZeroSet G A → HasClosedProjectedZeroLift G A
  dc_allOrders : HasProjectedZeroDCAllOrders G

/-- A smooth geometric family with UFF satisfies every formalized W1--W6/DC
obligation for its projected-zero family.  The complement theorem itself is
the remaining external theorem. -/
theorem projectedZeroWeakStructureCertificate
    {G : (n : ℕ) → Set (RealEuclideanFunction n)}
    (hG : IsGeometricFunctionFamily G)
    (hsmooth : IsEverywhereSmoothFunctionFamily G)
    (hUFF : HasUniformFiberFiniteness G) :
    ProjectedZeroWeakStructureCertificate G := by
  constructor
  · intro n A B hA hB
    exact hA.inter hG hB
  · intro n A hA
    exact hA.isProjectedZeroSet hG
  · intro n m A B hA hB
    exact hA.prod hG hB
  · intro n A hA e
    exact hA.linearEquiv_image hG e
  · intro n hn A hA
    exact hA.exists_affineSubspace_component_bound hG hUFF hn
  · intro n A hA
    exact hA.hasClosedLift hsmooth
  · intro n A hA
    obtain ⟨q, f, hf, hAf⟩ := hA
    refine ⟨q, f, hf, ?_, hG.isProjectedZeroSet_graph hf, hAf⟩
    intro N
    exact (hsmooth (n + q) f hf).of_le (by simp)

/-- A Boolean, projection-closed ambient family containing all projected zero
sets, together with the unary finiteness conclusion of the complement theorem.

The Karpinski--Macintyre/Wilkie theorem produces such an ambient closure.  It
does not assert that complements return to the original projected-zero class,
so this is deliberately distinct from `HasProjectedZeroComplements`. -/
structure ProjectedZeroComplementEnvelope
    (G : (n : ℕ) → Set (RealEuclideanFunction n)) where
  sets : (n : ℕ) → Set (Set (RealEuclidean n))
  projectedZero_mem : ∀ {n : ℕ} {A : Set (RealEuclidean n)},
    IsProjectedZeroSet G A → A ∈ sets n
  empty_mem : ∀ n : ℕ, (∅ : Set (RealEuclidean n)) ∈ sets n
  union_mem : ∀ {n : ℕ} {A B : Set (RealEuclidean n)},
    A ∈ sets n → B ∈ sets n → A ∪ B ∈ sets n
  compl_mem : ∀ {n : ℕ} {A : Set (RealEuclidean n)},
    A ∈ sets n → Aᶜ ∈ sets n
  linearEquiv_image_mem : ∀ {n : ℕ} {A : Set (RealEuclidean n)},
    A ∈ sets n → ∀ e : RealEuclidean n ≃ₗ[ℝ] RealEuclidean n,
      e '' A ∈ sets n
  existentialProjection_mem : ∀ {n m : ℕ}
    {A : Set (RealEuclidean (n + m))},
    A ∈ sets (n + m) → realEuclideanExistentialProjection A ∈ sets n
  unary_component_bound : ∀ {A : Set (RealEuclidean 1)}, A ∈ sets 1 →
    ∃ N : ℕ, ENat.card (ConnectedComponents A) ≤ N

/-- The exact external implication needed from the theorem of the complement:
the formalized weak-structure/DC certificate produces a Boolean,
projection-closed ambient family with finite unary component counts.  This is
a proposition recording the remaining input, not a claimed mathlib theorem. -/
def ProjectedZeroComplementPrinciple : Prop :=
  ∀ G : (n : ℕ) → Set (RealEuclideanFunction n),
    ProjectedZeroWeakStructureCertificate G →
      Nonempty (ProjectedZeroComplementEnvelope G)

/-- The stronger principle that would be needed to prove complement closure
of the *original* projected-zero family.  The reflection clause is additional
to the ambient conclusion of Karpinski--Macintyre. -/
def ProjectedZeroReflectingComplementPrinciple : Prop :=
  ∀ G : (n : ℕ) → Set (RealEuclideanFunction n),
    ProjectedZeroWeakStructureCertificate G →
      ∃ E : ProjectedZeroComplementEnvelope G,
        ∀ {n : ℕ} {A : Set (RealEuclidean n)},
          A ∈ E.sets n → IsProjectedZeroSet G A

/-- An ambient Boolean family is closed under universal coordinate
projection by the usual complement--existential--complement identity. -/
theorem ProjectedZeroComplementEnvelope.universalProjection_mem
    {G : (n : ℕ) → Set (RealEuclideanFunction n)}
    (E : ProjectedZeroComplementEnvelope G)
    {n m : ℕ} {A : Set (RealEuclidean (n + m))}
    (hA : A ∈ E.sets (n + m)) :
    realEuclideanUniversalProjection A ∈ E.sets n := by
  have hcompl : Aᶜ ∈ E.sets (n + m) := E.compl_mem hA
  have hproj : realEuclideanExistentialProjection Aᶜ ∈ E.sets n :=
    E.existentialProjection_mem hcompl
  have hresult : (realEuclideanExistentialProjection Aᶜ)ᶜ ∈ E.sets n :=
    E.compl_mem hproj
  convert hresult using 1
  ext x
  simp [realEuclideanUniversalProjection,
    realEuclideanExistentialProjection]

end Wilkie
