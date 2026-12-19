module

public import PeriodGeometry.Flow
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

@[expose] public section

/-!
# Changing the basis of all right logarithms at once

Conjugation preserves spectra and the additive continuation
law. The diagonal entries of a triangular matrix belong to
its spectrum.
-/

noncomputable section

set_option autoImplicit false

open Matrix Module SharpLN.LN

namespace SharpPeriods.Exponential

variable {n s r : ℕ}

def conjugate (U : (Mat r)ˣ) (X : Mat r) := (↑U⁻¹ : Mat r) * X * ↑U

namespace conjugate

variable (U V : (Mat r)ˣ) (X Y : Mat r)

theorem mul : conjugate U (X*Y) = conjugate U X * conjugate U Y := by
  simp [conjugate, mul_assoc]

theorem compose : conjugate (U*V) X = conjugate V (conjugate U X) := by
  simp [conjugate, mul_assoc]

theorem commute {M : Fin s → Mat r} (hc : Commuting M) : Commuting (fun i => conjugate U (M i)) := by
  intro i j
  change conjugate U (M i) * conjugate U (M j) = conjugate U (M j) * conjugate U (M i)
  rw [← mul, ← mul, (hc i j).eq]

theorem intertwine : (U : Mat r) * conjugate U X = X * (U : Mat r) := by
  simp [conjugate, ← mul_assoc]

theorem exp : NormedSpace.exp (conjugate U X) = conjugate U (NormedSpace.exp X) :=
  Matrix.exp_units_conj' _ _

theorem flow_eq (h : s ≤ n) (M : Fin s → Mat r) (w : Space n) :
    flow h (fun i => conjugate U (M i)) w = conjugate U (flow h M w) := by
  have he : weighted h (fun i => conjugate U (M i)) w = conjugate U (weighted h M w) := by
    simp only [weighted, conjugate, Finset.sum_mul, Finset.mul_sum, mul_smul_comm, smul_mul_assoc]
  unfold flow
  rw [he, exp]

theorem spectrum {a : ℂ} (ha : (endo (conjugate U X)).HasEigenvalue a) : (endo X).HasEigenvalue a := by
  obtain ⟨v,hv,h0⟩ := ha.exists_hasEigenvector
  have hv' : conjugate U X *ᵥ v = a • v := End.mem_eigenspace_iff.mp hv
  have hm : X *ᵥ ((U : Mat r) *ᵥ v) = a • ((U : Mat r) *ᵥ v) := by
    rw [mulVec_mulVec, ← intertwine, ← mulVec_mulVec, hv', Matrix.mulVec_smul]
  have hn : (U : Mat r) *ᵥ v ≠ 0 := by
    intro h
    apply h0
    have he := congrArg (fun u => (↑U⁻¹ : Mat r) *ᵥ u) h
    simpa only [mulVec_mulVec, Units.inv_mul, one_mulVec, mulVec_zero] using he
  intro he
  change (endo X).eigenspace a = ⊥ at he
  have h : (U : Mat r) *ᵥ v ∈ (endo X).eigenspace a := End.mem_eigenspace_iff.mpr hm
  rw [he] at h
  exact hn h

end conjugate

theorem diagonal_eigenvalue {X : Mat r} (h : X.IsUpperTriangular) (i : Fin r) :
    (endo X).HasEigenvalue (X i i) := by
  let Y := X - X i i • (1 : Mat r)
  have hy : Y.IsUpperTriangular := by
    intro j k hj
    have hne : j ≠ k := ne_of_gt hj
    simp only [Y, Matrix.sub_apply, h hj, Matrix.smul_apply, one_apply_ne hne, smul_zero, sub_self]
  have he : Y.det = 0 := by
    rw [det_of_isUpperTriangular hy]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [Y]
  obtain ⟨v,hv,he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr he
  have hval : X *ᵥ v = X i i • v := by simpa [Y, sub_mulVec, smul_mulVec, sub_eq_zero] using he
  intro hb
  change (endo X).eigenspace (X i i) = ⊥ at hb
  have hz : v ∈ (endo X).eigenspace (X i i) := End.mem_eigenspace_iff.mpr hval
  rw [hb] at hz
  exact hv hz

end SharpPeriods.Exponential
