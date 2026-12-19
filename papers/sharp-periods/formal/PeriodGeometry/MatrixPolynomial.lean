module

public import PeriodGeometry.LogPolynomial
import Mathlib.FieldTheory.IsAlgClosed.Spectrum

@[expose] public section

/-!
# Polynomial operations on monodromy matrices

Spectral mapping, commutation, and evaluation of a congruence
on a primary block are used to construct the matrix logarithms.
-/

noncomputable section

set_option autoImplicit false

open Polynomial Matrix Module

namespace SharpPeriods.Exponential

variable {r : ℕ}

theorem commute_polynomial_left {M N : Mat r} (hc : Commute M N) (P : Poly) :
    Commute (aeval M P) N := by
  rw [aeval_eq_sum_range]
  exact Commute.sum_left _ _ _ fun i _ => (hc.pow_left i).smul_left _

theorem commute_polynomial {M N : Mat r} (hc : Commute M N) (P Q : Poly) :
    Commute (aeval M P) (aeval N Q) :=
  commute_polynomial_left (commute_polynomial_left hc.symm Q).symm P

theorem polynomial_eigenvalue (M : Mat r) (P : Poly) {b : ℂ}
    (h : (endo (aeval M P)).HasEigenvalue b) :
    ∃ a, (endo M).HasEigenvalue a ∧ eval a P = b := by
  cases r with
  | zero =>
    obtain ⟨v,_,hv⟩ := h.exists_hasEigenvector
    exact (hv (Subsingleton.elim _ _)).elim
  | succ r =>
    obtain ⟨a,ha⟩ := (endo M).exists_eigenvalue
    have he : endo (aeval M P) = aeval (endo M) P :=
      (aeval_algHom_apply Matrix.toLinAlgEquiv' M P).symm
    rw [he, End.hasEigenvalue_iff_mem_spectrum,
      spectrum.map_polynomial_aeval_of_nonempty _ _ ⟨a, End.hasEigenvalue_iff_mem_spectrum.mp ha⟩] at h
    obtain ⟨x,hx,hb⟩ := h
    exact ⟨x,End.hasEigenvalue_iff_mem_spectrum.mpr hx,hb⟩

theorem eigenvalues (M : Mat r) : ∃ S : Finset ℂ, ∀ a, a ∈ S ↔ (endo M).HasEigenvalue a := by
  classical
  let E := {a : ℂ | (endo M).HasEigenvalue a}
  choose v hv using fun a : E => a.property.exists_hasEigenvector
  have hi := (endo M).eigenvectors_linearIndependent' (fun a : E => a.val) Subtype.val_injective v hv
  let _ : Finite E := hi.finite
  exact ⟨E.toFinite.toFinset,fun _ => E.toFinite.mem_toFinset⟩

theorem aeval_scalar (M : Mat r) (a : ℂ) : aeval M (C a) = a • (1 : Mat r) := by
  rw [aeval_C, Algebra.algebraMap_eq_smul_one]

theorem primary_killed {M : Mat r} {a : ℂ} {v : Fin r → ℂ}
    (hv : v ∈ (endo M).maxGenEigenspace a) {P : Poly} (h : (X-C a)^r ∣ P) :
    aeval M P *ᵥ v = 0 := by
  obtain ⟨Q,rfl⟩ := h
  rw [mul_comm, map_mul, map_pow, map_sub, aeval_X, aeval_scalar, ← mulVec_mulVec,
    killed_on_eigenspace hv, mulVec_zero]

theorem exp_truncated {M : Mat r} {v : Fin r → ℂ} {P : Poly}
    (h : (aeval M P)^r *ᵥ v = 0) :
    NormedSpace.exp (aeval M P) *ᵥ v = aeval M (truncated r P) *ᵥ v := by
  have he := exp_killed h 1
  simp only [one_smul, one_pow, mul_one] at he
  rw [he]
  simp only [truncated, map_sum, map_mul, aeval_scalar, map_pow, smul_mul_assoc, one_mul,
    sum_mulVec, smul_mulVec]

/-- It suffices to compare two actions on all primary blocks. -/
theorem eq_on_primary (M A B : Mat r)
    (h : ∀ a, (endo M).HasEigenvalue a → ∀ v ∈ (endo M).maxGenEigenspace a, A *ᵥ v = B *ᵥ v) :
    A = B := by
  have he (v : Fin r → ℂ) : A *ᵥ v = B *ᵥ v := by
    have hv : v ∈ ⨆ a, (endo M).maxGenEigenspace a := by
      rw [End.iSup_maxGenEigenspace_eq_top]; trivial
    refine Submodule.iSup_induction _ (motive := fun v => A *ᵥ v = B *ᵥ v) hv ?_ (by simp) ?_
    · intro a w hw
      by_cases hz : w = 0
      · simp [hz]
      · exact h a (eigenvalue_of_ne_zero hw hz) w hw
    · intro x y hx hy
      rw [mulVec_add, mulVec_add, hx, hy]
  ext i j
  simpa only [mulVec_single_one, col_apply] using congrFun (he (Pi.single j 1)) i

end SharpPeriods.Exponential