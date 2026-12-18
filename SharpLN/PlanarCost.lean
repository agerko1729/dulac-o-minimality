module

public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Planar image estimates from pairwise distances

On the real coordinate square the Hausdorff measure of dimension
two is Lebesgue measure. Changing the parameter from the Euclidean
complex plane costs a factor of two in the Lipschitz area estimate.
-/

namespace SharpLN.PlanarCost

open Set Function MeasureTheory
open scoped NNReal ENNReal

noncomputable section

set_option autoImplicit false

abbrev Plane := ℝ × ℝ

private theorem area_lip {K : ℝ≥0} {f : Plane → Plane} {s : Set Plane}
    (h : LipschitzOnWith K f s) (hs : volume s ≠ ⊤) :
    volume.real (f '' s) ≤ (K : ℝ)^2 * volume.real s := by
  have ht := h.hausdorffMeasure_image_le (by norm_num : (0 : ℝ) ≤ 2)
  rw [hausdorffMeasure_prod_real, ENNReal.rpow_two] at ht
  simpa [Measure.real] using ENNReal.toReal_mono (by finiteness) ht

private theorem norm_plane (z w : ℂ) :
    dist z w ≤ Real.sqrt 2 * dist (Complex.measurableEquivRealProd z)
      (Complex.measurableEquivRealProd w) := by
  simpa [dist_eq_norm, Complex.measurableEquivRealProd_apply, Prod.norm_def] using
    Complex.norm_le_sqrt_two_mul_max (z-w)

theorem graph {X : Type*} {f : X → ℂ} {g : X → Plane} {U : Set X} {K : ℝ}
    (hK : 0 ≤ K) (hs : volume (f '' U) ≠ ⊤)
    (h : ∀ x ∈ U, ∀ y ∈ U, dist (g x) (g y) ≤ K * dist (f x) (f y)) :
    volume.real (g '' U) ≤ 2 * K^2 * volume.real (f '' U) := by
  classical
  let e := Complex.measurableEquivRealProd
  let D := (e ∘ f) '' U
  let F : Plane → Plane := fun t => if ht : t ∈ D then g (Classical.choose ht) else 0
  have hF (x : X) (hx : x ∈ U) : F (e (f x)) = g x := by
    have ht : e (f x) ∈ D := ⟨x, hx, rfl⟩
    obtain ⟨hy, he⟩ := Classical.choose_spec ht
    have he' := e.injective he
    have hh := h _ hy x hx
    rw [he', dist_self, mul_zero, dist_le_zero] at hh
    exact (dite_eq_left ht).trans hh
  have he : volume D = volume (f '' U) := by
    have hp := Complex.volume_preserving_equiv_real_prod.measure_preimage_emb e.measurableEmbedding D
    rw [← hp]
    congr 1
    simp [D, image_comp, e]
  have him : F '' D = g '' U := by
    rw [show D = (e ∘ f) '' U from rfl, ← image_comp]
    exact image_congr hF
  let L : ℝ≥0 := ⟨K * Real.sqrt 2, mul_nonneg hK (Real.sqrt_nonneg _)⟩
  have hl : LipschitzOnWith L F D := by
    apply lipschitzOnWith_iff_dist_le_mul.mpr
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    simp only [Function.comp_apply, hF x hx, hF y hy]
    refine (h x hx y hy).trans ?_
    change _ ≤ K * Real.sqrt 2 * dist (e (f x)) (e (f y))
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (norm_plane _ _) hK
  have hh := area_lip hl (he.symm ▸ hs)
  have hsq : (L : ℝ)^2 = 2 * K^2 := by
    change (K * Real.sqrt 2)^2 = _
    rw [mul_pow, Real.sq_sqrt (by norm_num), mul_comm]
  simpa only [him, hsq, Measure.real, he] using hh

def stretch (s : ℝ) : Plane →ₗ[ℝ] Plane :=
  LinearMap.prodMap LinearMap.id (s • LinearMap.id)

theorem stretched (s : ℝ) (hs : 0 ≤ s) (D : Set Plane) :
    volume.real (stretch s '' D) = s * volume.real D := by
  have h : (stretch s).det = s := by
    simp [stretch, LinearMap.det_prodMap]
  have : (volume : Measure Plane).IsAddHaarMeasure :=
    inferInstanceAs (Measure.IsAddHaarMeasure ((volume : Measure ℝ).prod (volume : Measure ℝ)))
  have hh := Measure.addHaar_image_linearMap volume (stretch s) D
  simp only [Measure.real, hh, h, abs_of_nonneg hs,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hs]

end
end SharpLN.PlanarCost
