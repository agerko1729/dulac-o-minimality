module

public import PeriodGeometry.MatrixLog

@[expose] public section

/-!
# Quasi-unipotence suffices

Neither the power making the monodromy unipotent nor the
nilpotence order enters the sector cost.
-/

noncomputable section

set_option autoImplicit false

open Matrix Module

namespace SharpPeriods.Exponential

variable {r : ℕ}

def QuasiUnipotent (M : Mat r) : Prop := ∃ k : ℕ, k ≠ 0 ∧ IsNilpotent (M^k-1)

private theorem act_pow {M : Mat r} {v : Fin r → ℂ} {a : ℂ}
    (h : M *ᵥ v = a • v) (k : ℕ) : M^k *ᵥ v = a^k • v := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ← mulVec_mulVec, ih, mulVec_smul, h, smul_smul, pow_succ]

theorem QuasiUnipotent.eigenvalue {M : Mat r} (h : QuasiUnipotent M)
    {a : ℂ} (ha : (endo M).HasEigenvalue a) : ∃ k : ℕ, k ≠ 0 ∧ a^k = 1 := by
  obtain ⟨k,hk,t,ht⟩ := h
  obtain ⟨v,hv,hn⟩ := ha.exists_hasEigenvector
  have hMv : M *ᵥ v = a • v := End.mem_eigenspace_iff.mp hv
  have hs : (M^k-1) *ᵥ v = (a^k-1) • v := by
    rw [sub_mulVec, one_mulVec, act_pow hMv, sub_smul, one_smul]
  have he := act_pow hs t
  rw [ht, zero_mulVec] at he
  have h0 : (a^k-1)^t = 0 := (smul_eq_zero.mp he.symm).resolve_right hn
  refine ⟨k,hk,?_⟩
  by_contra h
  exact pow_ne_zero _ (sub_ne_zero.mpr h) h0

theorem circle_of_roots (M : Mat r)
    (h : ∀ a : ℂ, (endo M).HasEigenvalue a → ∃ k : ℕ, k ≠ 0 ∧ a^k = 1) : CircleSpectrum M := by
  intro a ha
  obtain ⟨k,hk,he⟩ := h a ha
  apply (pow_left_inj₀ (norm_nonneg _) zero_le_one hk).mp
  simp only [← norm_pow, he, norm_one, one_pow]

theorem QuasiUnipotent.circle {M : Mat r} (h : QuasiUnipotent M) : CircleSpectrum M :=
  circle_of_roots _ fun _ ha => h.eigenvalue ha

end SharpPeriods.Exponential