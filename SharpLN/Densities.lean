module

public import SharpLN.FlagBounds
public import SharpLN.Fibers
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
# From the product boundary rule to the fiber inequality in Lemma 2.1

An identity tested on every smooth compactly supported form gives a
pointwise identity almost everywhere. The measure-theoretic step is
needed because the signs on different flags need not agree. The
construction of the densities and the product boundary rule are
separate geometric obligations.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN.Flags

open Set MeasureTheory
open scoped Topology ContDiff

variable {ι : Type*} [Fintype ι] (a : ι → ι → ℝ)

theorem map_flagSum {M N : Type*} [AddCommGroup M] [Module ℝ M]
    [AddCommGroup N] [Module ℝ N] (L : M →ₗ[ℝ] N)
    (j : ℕ) (s : ι) (T : List ι → ι → M) :
    L (flagSum a j s T) = flagSum a j s (fun p z => L (T p z)) := by
  induction j generalizing s T with
  | zero => rfl
  | succ j ih =>
    rw [flagSum, map_sum, flagSum]
    exact Finset.sum_congr rfl fun t _ => by rw [map_smul, ih]; rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Real-valued locally integrable representatives. -/
def densities (μ : Measure E) : Submodule ℝ (E → ℝ) where
  carrier := {f | LocallyIntegrable f μ}
  add_mem' hf hg := LocallyIntegrable.add hf hg
  zero_mem' := locallyIntegrable_zero
  smul_mem' c _ hf := LocallyIntegrable.smul hf c

/-- Testing a density by a compactly supported function is linear.
The integral exists because of local integrability. -/
noncomputable def pairing (μ : Measure E) (g : E → ℝ)
    (hg : Continuous g) (hK : HasCompactSupport g) : densities μ →ₗ[ℝ] ℝ where
  toFun f := ∫ y, g y • f.val y ∂μ
  map_add' f₁ f₂ := by
    change (∫ y, g y • (f₁.val y + f₂.val y) ∂μ) = _
    simp_rw [smul_add]
    exact integral_add
      (LocallyIntegrable.integrable_smul_left_of_hasCompactSupport f₁.prop hg hK)
      (LocallyIntegrable.integrable_smul_left_of_hasCompactSupport f₂.prop hg hK)
  map_smul' c f := by
    change (∫ y, g y * (c * f.val y) ∂μ) = c * ∫ y, g y * f.val y ∂μ
    simp_rw [mul_left_comm (g _) c]
    exact integral_const_mul _ _

/-- The algebraic product rule on each test function implies
the signed identity of the densities almost everywhere. -/
theorem ae_signed_identity (μ : Measure E) (rank : ι → ℕ)
    (hr : ∀ s t, a s t ≠ 0 → rank t < rank s)
    (haa : ∀ s u, ∑ t, a s t * a t u = 0)
    (s : ι) (T : List ι → ι → densities μ)
    (hprod : ∀ g : E → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
      ∃ f : List ι → ι → ℝ, ∀ p z, Incident a s p z →
        (∫ y, g y • (T p z).val y ∂μ) = productBoundary a f p z) :
    ∀ᵐ y ∂μ, ∑ j ∈ Finset.range (rank s + 1),
      flagSum a j s (fun p z => (T p z).val y) = 0 := by
  let F : densities μ := ∑ j ∈ Finset.range (rank s + 1), flagSum a j s T
  have hweak : ∀ (g : E → ℝ), ContDiff ℝ ∞ g → HasCompactSupport g →
      (∫ y, g y • F.val y ∂μ) = 0 := by
    intro g hg hK
    obtain ⟨f, hf⟩ := hprod g hg hK
    let L := pairing μ g hg.continuous hK
    change L F = 0
    unfold F
    simp only [map_sum, map_flagSum]
    exact signed_identity a rank hr haa s _ f hf
  have hae := ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (show LocallyIntegrable F.val μ from F.prop) hweak
  filter_upwards [hae] with y hy
  let L : densities μ →ₗ[ℝ] ℝ := (LinearMap.proj y).comp (densities μ).subtype
  change L F = 0 at hy
  unfold F at hy
  simp only [map_sum, map_flagSum] at hy
  exact hy

/-- The count for every fiber, given a product boundary rule and
change-of-variables data for the incident strata. Only the terminal
density is subject to the lower-dimensional estimate. The sum in
`hN` is the one at the end of the lemma in the paper. -/
theorem fiber_le_of_stokes {X : Type*} [TopologicalSpace X] [T2Space X]
    (μ : Measure E) [μ.IsOpenPosMeasure] (rank : ι → ℕ)
    (hr : ∀ s t, a s t ≠ 0 → rank t < rank s)
    (haa : ∀ s u, ∑ t, a s t * a t u = 0)
    (s : ι) (T : List ι → ι → densities μ) (g : X → E) (hg : IsOpenMap g)
    (hprod : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∃ f : List ι → ι → ℝ, ∀ p z, Incident a s p z →
        (∫ y, φ y • (T p z).val y ∂μ) = productBoundary a f p z)
    (htop : ∀ᵐ y ∂μ, (g ⁻¹' {y}).Finite ∧ ((g ⁻¹' {y}).ncard : ℝ) = (T [] s).val y)
    (P : ℝ) (hnum : (Fintype.card ι : ℝ) ≤ P) (ha : ∀ i j, |a i j| ≤ P)
    (A : ℕ → ℝ) (hA : ∀ j, 0 ≤ A j)
    (hminor : ∀ p z, 0 < p.length → p.length ≤ rank s → Incident a s p z →
      ∀ᵐ y ∂μ, |(T p z).val y| ≤ A (rank s - p.length))
    (N : ℕ) (hN : ∑ j ∈ Finset.range (rank s), P^(2*(j+1)) * A (rank s-(j+1)) ≤ N)
    (y : E) :
    (g ⁻¹' {y}).Finite ∧ (g ⁻¹' {y}).ncard ≤ N := by
  have hm : ∀ᵐ u ∂μ, ∀ p z, 0 < p.length → p.length ≤ rank s → Incident a s p z →
      |(T p z).val u| ≤ A (rank s - p.length) := by
    refine ae_all_iff.mpr fun p => ae_all_iff.mpr fun z => ?_
    by_cases h : 0 < p.length ∧ p.length ≤ rank s ∧ Incident a s p z
    · filter_upwards [hminor p z h.1 h.2.1 h.2.2] with u hu _ _ _
      exact hu
    · exact Filter.Eventually.of_forall fun _ h1 h2 h3 => (h ⟨h1, h2, h3⟩).elim
  have bound : ∀ᵐ u ∂μ, (g ⁻¹' {u}).encard ≤ N := by
    filter_upwards [ae_signed_identity a μ rank hr haa s T hprod, htop, hm] with u hs ht hl
    have hle := top_le a P hnum ha (rank s) s (fun p z => (T p z).val u) A hA hs hl
    have hreal : ((g ⁻¹' {u}).ncard : ℝ) ≤ N :=
      ht.2.le.trans ((le_abs_self _).trans (hle.trans hN))
    exact encard_le_coe_iff_finite_ncard_le.mpr ⟨ht.1, Nat.cast_le.mp hreal⟩
  exact encard_le_coe_iff_finite_ncard_le.mp (fiber_le_of_dense hg (μ.dense_of_ae bound) y)

end SharpLN.Flags
