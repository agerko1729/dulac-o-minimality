module

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Topology.UniformSpace.Matrix

@[expose] public section

/-!
# The exponential of a complex matrix on its generalized eigenspaces

The nilpotent series terminates on a generalized eigenvector even
when the nilpotent part for that eigenvalue acts on the full space.
Decomposing vectors this way avoids choosing a Jordan basis.
-/

noncomputable section

set_option autoImplicit false

open Matrix Module
open scoped Matrix.Norms.Operator

namespace SharpPeriods.Exponential

abbrev Mat (r : ℕ) := Matrix (Fin r) (Fin r) ℂ

variable {r k : ℕ}

abbrev endo (M : Mat r) : Module.End ℂ (Fin r → ℂ) := toLinAlgEquiv' M

theorem scalar_exp (a : ℂ) : NormedSpace.exp (a • (1 : Mat r)) = Complex.exp a • (1 : Mat r) := by
  rw [smul_one_eq_diagonal, Matrix.exp_diagonal, Pi.exp_def, ← Complex.exp_eq_exp_ℂ,
    smul_one_eq_diagonal]

/-- On a vector killed by the `k`th power, the series truncates
at order `k-1`. The matrix itself need not be nilpotent. -/
theorem exp_killed {M : Mat r} {v : Fin r → ℂ} (hv : (M^k) *ᵥ v = 0) (u : ℂ) :
    NormedSpace.exp (u • M) *ᵥ v =
      ∑ a ∈ Finset.range k, ((a.factorial : ℂ)⁻¹ * u^a) • ((M^a) *ᵥ v) := by
  let L : Mat r →ₗ[ℂ] (Fin r → ℂ) := (mulVecBilin ℂ ℂ).flip v
  have h := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (u • M)).map L
    L.continuous_of_finiteDimensional
  change HasSum (fun a : ℕ => ((a.factorial : ℂ)⁻¹ • (u • M)^a) *ᵥ v)
    (NormedSpace.exp (u • M) *ᵥ v) at h
  simp only [smul_pow, smul_smul, smul_mulVec] at h
  refine h.unique (hasSum_sum_of_ne_finset_zero fun a ha => ?_)
  have hak : k ≤ a := by simpa using ha
  have hz : (M^a) *ᵥ v = 0 := by
    rw [← Nat.sub_add_cancel hak, pow_add, ← mulVec_mulVec, hv, mulVec_zero]
  simp only [hz, smul_zero]

/-- Generalized eigenvectors in dimension `r` need at most `r` powers. -/
theorem killed_on_eigenspace {M : Mat r} {a : ℂ} {v : Fin r → ℂ}
    (h : v ∈ (endo M).maxGenEigenspace a) :
    ((M - a • 1)^r) *ᵥ v = 0 := by
  rw [End.maxGenEigenspace_eq_genEigenspace_finrank, finrank_pi, Fintype.card_fin,
    End.mem_genEigenspace_nat, LinearMap.mem_ker] at h
  have he : toLinAlgEquiv' ((M - a • 1)^r) = (toLinAlgEquiv' M - a • 1)^r := by
    rw [map_pow, map_sub, map_smul, map_one]
  rw [endo, ← he] at h
  exact h

theorem exp_on_eigenspace {M : Mat r} {a : ℂ} {v : Fin r → ℂ}
    (h : v ∈ (endo M).maxGenEigenspace a) (u : ℂ) :
    NormedSpace.exp (u • M) *ᵥ v = Complex.exp (a*u) •
      ∑ b ∈ Finset.range r, ((b.factorial : ℂ)⁻¹ * u^b) • ((M - a • 1)^b *ᵥ v) := by
  have he : u • M = (a*u) • 1 + u • (M-a • 1) := by
    rw [smul_sub, smul_smul, mul_comm u a, ← add_sub_assoc, add_sub_cancel_left]
  rw [he, Matrix.exp_add_of_commute _ _ ((Commute.one_left _).smul_left _),
    scalar_exp, ← mulVec_mulVec, smul_mulVec, one_mulVec, exp_killed (killed_on_eigenspace h)]

theorem eigenvalue_of_ne_zero {M : Mat r} {a : ℂ} {v : Fin r → ℂ}
    (h : v ∈ (endo M).maxGenEigenspace a) (hv : v ≠ 0) :
    (endo M).HasEigenvalue a := by
  apply End.HasUnifEigenvalue.lt (k := ⊤) zero_lt_one
  intro he
  change v ∈ (endo M).genEigenspace a ⊤ at h
  rw [he] at h
  exact hv h

/-- Every eigenvalue occurs among the `r` real frequencies, allowing
repetition or padding by zeros if there are fewer eigenvalues. -/
theorem frequencies (M : Mat r)
    (h : ∀ a, (endo M).HasEigenvalue a → a.im = 0 ∧ |a.re| ≤ 1) :
    ∃ α : Fin r → ℝ, (∀ j, |α j| ≤ 1) ∧
      ∀ a, (endo M).HasEigenvalue a → ∃ j, (α j : ℂ) = a := by
  classical
  let f := endo M
  let E := {a : ℂ // f.HasEigenvalue a}
  choose v hv using fun a : E => a.property.exists_hasEigenvector
  have hi := f.eigenvectors_linearIndependent' (fun a : E => a.val) Subtype.val_injective v hv
  let _ : Finite E := hi.finite
  let _ := Fintype.ofFinite E
  have hd : Fintype.card E ≤ r := by simpa using hi.fintype_card_le_finrank
  let e := Fintype.equivFin E
  let α := fun j : Fin r => if hj : j.val < Fintype.card E then (e.symm ⟨j.val, hj⟩).val.re else 0
  refine ⟨α, fun j => ?_, fun a ha => ?_⟩
  · unfold α
    split
    · exact (h _ (e.symm _).property).2
    · simp
  · refine ⟨Fin.castLE hd (e ⟨a, ha⟩), ?_⟩
    have he : α (Fin.castLE hd (e ⟨a, ha⟩)) = a.re := by simp [α]
    rw [he]
    exact Complex.ext rfl (h _ ha).1.symm

end SharpPeriods.Exponential
