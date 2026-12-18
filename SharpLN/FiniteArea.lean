module

public import SharpLN.ProjectedSheets

/-!
# Finite total area for the top term in Lemma 2.1

Compactness is used only for finiteness of the integral. The auxiliary
coefficient bound and the volume of the projected container are not
inserted into any polynomial fiber estimate.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN.Sheets

open FiberDescent Set MeasureTheory Function Minors
open scoped ENNReal

noncomputable section

variable {m q k D : ℕ} {b η : ℝ} {p : Piece m k}

namespace Selection

variable {a : Atlas p.map} {C : ℝ} (h : Selection a C)

theorem inj (i : ℕ) : InjOn (h.sectionMap i) (a.domain i) :=
  (h.choose i).inject.mono sdiff_subset

theorem derivative (i : ℕ) :
    ∀ t ∈ a.domain i,
      HasFDerivWithinAt (h.sectionMap i) (fderiv ℝ (h.sectionMap i) t) (a.domain i) t :=
  fun t ht => ((h.choose i).diff t ht.1).hasFDerivAt.hasFDerivWithinAt

theorem measurable_target (i : ℕ) : MeasurableSet (h.split.target i) := by
  rw [← h.image_domain i]
  exact measurable_image_of_fderivWithin (a.measurable_domain i) (h.derivative i) (h.inj i)

theorem chart_area (hc : 0 ≤ C) (i : ℕ) :
    ∫⁻ t in a.domain i, ENNReal.ofReal |(fderiv ℝ (a.map i) t).det| ≤
      ENNReal.ofReal C * volume (h.split.target i) := by
  have he := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
    (a.measurable_domain i) (h.derivative i) (h.inj i) (fun _ => 1)
  rw [h.image_domain] at he
  simp only [lintegral_one, Measure.restrict_apply_univ, mul_one] at he
  rw [he, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem (a.measurable_domain i)] with x hx
  rw [← ENNReal.ofReal_mul hc]
  exact ENNReal.ofReal_le_ofReal ((h.choose i).bound x hx.1)

theorem area_bound (hc : 0 ≤ C) :
    a.area ≤ ENNReal.ofReal C * ∫⁻ y, mass h.picked y := by
  rw [h.split.unweighted h.measurable_target, ← ENNReal.tsum_mul_left]
  exact ENNReal.tsum_le_tsum (h.chart_area hc)

theorem picked_finite (K : Set (E m)) (hK : IsCompact K) (hs : p.source ⊆ K)
    (hp : SignBudget coords p.source D) : ∫⁻ y, mass h.picked y ≠ ∞ := by
  classical
  let U := ⋃ s : Fin k → Fin m, projection s '' K
  have hu : IsCompact U := isCompact_iUnion fun i => hK.image (projection i).continuous
  let N := m^k * (D+k+4)^componentExponent m
  have he : ∫⁻ y, mass h.picked y ≤ ∫⁻ y, U.indicator (fun _ => (N : ℝ≥0∞)) y := by
    apply lintegral_mono
    intro y
    by_cases hy : y ∈ U
    · rw [Set.indicator_of_mem hy]
      exact h.count hp y
    · have he : h.picked ⁻¹' {y} = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro x hx
        apply hy
        exact mem_iUnion_of_mem (h.choose (a.split.label x)).index ⟨x.val, hs x.prop, hx⟩
      simp [mass, he]
  rw [lintegral_indicator hu.measurableSet, setLIntegral_const] at he
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (by simp) hu.measure_ne_top) he

end Selection

/-- Chart area is finite, with no hypothesis on the number of fibers. -/
theorem finite_atlas (d : Presentation q b η D p) (hlt : η < b) (hne : p.source.Nonempty) :
    ∃ a : Atlas p.map, a.area ≠ ∞ := by
  obtain ⟨a, C, hc, hs⟩ := controlled_atlas d hlt hne
  let h : Selection a C := ⟨fun i => Classical.choice (hs i)⟩
  have ht := h.picked_finite d.K d.compact d.included d.piece_cost
  exact ⟨a, ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ht)
    (h.area_bound hc.le)⟩

/-- Unconditional existence of the top counting density for a
factored presentation, in every dimension. -/
theorem top_count (d : Presentation q b η D p) (hlt : η < b) :
    ∃ T : Flags.densities (volume : Measure (E k)),
      ∀ᵐ y ∂(volume : Measure (E k)), (p.map ⁻¹' {y}).Finite ∧
        ((p.map ⁻¹' {y}).ncard : ℝ) = T.val y := by
  by_cases hne : p.source.Nonempty
  · obtain ⟨a, h⟩ := finite_atlas d hlt hne
    exact ⟨a.density h, a.ae_count h⟩
  refine ⟨0, Filter.Eventually.of_forall fun y => ?_⟩
  have he : p.map ⁻¹' {y} = ∅ := eq_empty_iff_forall_notMem.mpr fun x _ => hne ⟨x, x.prop⟩
  simp [he]

end
end SharpLN.Sheets
