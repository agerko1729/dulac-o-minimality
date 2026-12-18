module

public import SharpLN.StripGeometry
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Selecting short cuts

This is the integration step of §4.1. A bound on the energy of the depth
coordinate and a coarea inequality control the mean length over a full
unit strip. The cut can avoid an arbitrary null exceptional set.
-/

@[expose] public section

noncomputable section

namespace SharpLN.Strips

open MeasureTheory Set

set_option autoImplicit false

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

/-- Cauchy--Schwarz with independent upper bounds on area and energy. -/
theorem integral_le_sqrt_energy_area {g : X → ℝ} {A E : ℝ} (hA : 0 < A) (hE : 0 < E)
    (hg : Integrable g μ) (hg2 : Integrable (fun x => g x ^ 2) μ)
    (ha : μ.real univ ≤ A) (he : (∫ x, g x ^ 2 ∂μ) ≤ E) :
    (∫ x, g x ∂μ) ≤ Real.sqrt (E * A) := by
  let B := Real.sqrt (E * A)
  have hB : 0 < B := Real.sqrt_pos.mpr (mul_pos hE hA)
  have hB2 : B ^ 2 = E * A := Real.sq_sqrt (mul_pos hE hA).le
  have hpoint (x : X) : (2 * B) * g x ≤ A * g x ^ 2 + E := by
    apply (mul_le_mul_iff_right₀ hA).mp
    nlinarith only [hB2, sq_nonneg (A * g x - B)]
  have hc : Integrable (fun _ : X => E) μ := integrable_const _
  have hle : (∫ x, (2 * B) * g x ∂μ) ≤ ∫ x, A * g x ^ 2 + E ∂μ :=
    integral_mono (hg.const_mul _) ((hg2.const_mul A).add hc) hpoint
  rw [integral_add (hg2.const_mul A) hc, integral_const_mul, integral_const_mul,
    integral_const, smul_eq_mul] at hle
  change (∫ x, g x ∂μ) ≤ B
  apply (mul_le_mul_iff_right₀ hB).mp
  nlinarith only [hle, hB2, mul_le_mul_of_nonneg_left he hA.le,
    mul_le_mul_of_nonneg_right ha hE.le]

/-- A unit interval has a short interior cut with any prescribed
almost-everywhere properties. -/
theorem exists_short_cut {a B : ℝ} (hB : 0 < B) {ℓ : ℝ → ℝ} {good : ℝ → Prop}
    (hℓ : IntegrableOn ℓ (Ioo a (a + 1)))
    (hmean : (∫ u in Ioo a (a + 1), ℓ u) ≤ B)
    (hgood : ∀ᵐ u ∂volume.restrict (Ioo a (a + 1)), good u) :
    ∃ u ∈ Ioo a (a + 1), good u ∧ ℓ u ≤ 2 * B := by
  by_contra! h
  have hle : (∫ _ in Ioo a (a + 1), (2 * B)) ≤ ∫ u in Ioo a (a + 1), ℓ u := by
    apply integral_mono_ae (integrableOn_const (by simp [Real.volume_Ioo])) hℓ
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hgood] with u hu hg
    exact (h u hu hg).le
  rw [setIntegral_const, Real.volume_real_Ioo_of_le (by linarith),
    add_sub_cancel_left, one_smul] at hle
  linarith

variable {t g : X → ℝ} {ℓ : ℝ → ℝ} {good : ℝ → Prop} {q ε W V L : ℝ}

/-- The analytic estimates required on a full strip in depth coordinates.
`g` is the norm of the gradient and `ℓ` gives level lengths. -/
structure CutEnergy (μ : Measure X) (t g : X → ℝ) (ℓ : ℝ → ℝ)
    (good : ℝ → Prop) (q : ℝ) (i : ℕ) : Prop where
  gradient : IntegrableOn g (t ⁻¹' Ico (i : ℝ) (i + 1)) μ
  square : IntegrableOn (fun x => g x ^ 2) (t ⁻¹' Ico (i : ℝ) (i + 1)) μ
  length : IntegrableOn ℓ (Ioo (i : ℝ) (i + 1))
  energy : (∫ x in t ⁻¹' Ico (i : ℝ) (i + 1), g x ^ 2 ∂μ) ≤ 2 * Real.pi * q
  coarea : (∫ u in Ioo (i : ℝ) (i + 1), ℓ u) ≤
    ∫ x in t ⁻¹' Ico (i : ℝ) (i + 1), g x ∂μ
  regular : ∀ᵐ u ∂volume.restrict (Ioo (i : ℝ) (i + 1)), good u

/-- Existence of an admissible cut of length at most `2√(2πqε)`. -/
theorem CutEnergy.short_cut {i : ℕ} (h : CutEnergy μ t g ℓ good q i)
    (hε : 0 < ε) (hq : 0 < q) (hi : unitMass μ t i ≤ ε) :
    ∃ u ∈ Ioo (i : ℝ) (i + 1), good u ∧ ℓ u ≤ 2 * Real.sqrt (2 * Real.pi * q * ε) := by
  have ha : (μ.restrict (t ⁻¹' Ico (i : ℝ) (i + 1))).real univ ≤ ε := by
    simpa [Measure.real, unitMass, mass] using hi
  have hgrad := integral_le_sqrt_energy_area hε
    (show 0 < 2 * Real.pi * q by positivity) h.gradient h.square ha h.energy
  exact exists_short_cut (by positivity) h.length (h.coarea.trans hgrad) h.regular

/-- Reduce the local inputs for strip grouping to energy, coarea and a
bound between two short admissible cuts. -/
theorem cutBounds_of_energy {ν : Measure X}
    (hε : 0 < ε) (hq : 0 < q) (hL : 0 ≤ L)
    (hfull : ∀ i : ℕ, i < ⌊L⌋₊ → unitMass ν t i ≤ W)
    (hlast : mass ν t ⌊L⌋₊ L ≤ W)
    (henergy : ∀ i : ℕ, i < ⌊L⌋₊ → unitMass μ t i ≤ ε → CutEnergy μ t g ℓ good q i)
    (hpair : ∀ u v : ℝ, 0 < u → u + 1 < v → v < L → good u → good v →
      ℓ u ≤ 2 * Real.sqrt (2 * Real.pi * q * ε) →
      ℓ v ≤ 2 * Real.sqrt (2 * Real.pi * q * ε) →
      μ.real (t ⁻¹' Ioo u v) ≤ 2 * ε → ν.real (t ⁻¹' Ioo u v) ≤ 2 * V) :
    CutBounds μ ν t L ε W V := by
  refine ⟨hfull, hlast, ?_⟩
  intro a b hab hbn hs ha
  have hma := hs a le_rfl (by omega)
  have hmb := hs b (by omega) le_rfl
  obtain ⟨u, hu, hgu, hlu⟩ := (henergy a (by omega) hma).short_cut hε hq hma
  obtain ⟨v, hv, hgv, hlv⟩ := (henergy b hbn hmb).short_cut hε hq hmb
  have hbr : (b : ℝ) + 1 ≤ ⌊L⌋₊ := by exact_mod_cast (show b + 1 ≤ ⌊L⌋₊ by omega)
  have har : (a : ℝ) + 2 ≤ b := by exact_mod_cast (show a + 2 ≤ b by omega)
  have hreg : t ⁻¹' Ioo u v ⊆ t ⁻¹' Ico (a : ℝ) (b + 1) :=
    fun _ hx => ⟨(hu.1.trans hx.1).le, hx.2.trans hv.2⟩
  refine ⟨u, ⟨hu.1.le, hu.2⟩, v, ⟨hv.1.le, hv.2⟩, ?_⟩
  exact hpair u v ((Nat.cast_nonneg a).trans_lt hu.1) (by linarith [hu.2, hv.1])
    (hv.2.trans_le (hbr.trans (Nat.floor_le hL))) hgu hgv hlu hlv
    ((measureReal_mono hreg).trans ha)

end SharpLN.Strips
