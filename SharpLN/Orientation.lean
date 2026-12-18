module

public import SharpLN.Angles
public import SharpLN.Fibers
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Local orientation and openness in Lemma 2.1

Work in a chart with tangent space of the same dimension as the
target. No estimate on the inverse of the tangent map B is used.
-/

@[expose] public section

set_option autoImplicit false

open Set Filter Function
open scoped Topology

namespace SharpLN

variable {E W : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The projected homotopy of factored differentials in a chart. -/
noncomputable def coframe (L : W →L[ℝ] E) (A : W →L[ℝ] W) (B : E →L[ℝ] W)
    (t : ℝ) : E →L[ℝ] E :=
  L.comp B + t • (L.comp (A.comp B) - L.comp B)

/-- If the angle strictly exceeds the perturbation, rank is
preserved at every time along the homotopy. -/
theorem coframe_injective (L : W →L[ℝ] E) (A : W →L[ℝ] W) (B : E →L[ℝ] W)
    (hL : ∀ w, ‖L w‖ ≤ ‖w‖) (hB : Injective B) (b η : ℝ) (hlt : η < b)
    (hang : ∀ x, b * ‖B x‖ ≤ ‖L (B x)‖) (hpert : ∀ w, ‖A w - w‖ ≤ η * ‖w‖)
    {t : ℝ} (ht : t ∈ Icc 0 1) :
    Injective (coframe L A B t) := by
  have hker : ∀ x, coframe L A B t x = 0 → x = 0 := by
    intro x hx
    have h := perturbed_angle L hL (B x) (A (B x)) 0 b η t ht
      (by simpa using hang x) (hpert _)
    have he : L (B x + t • (A (B x) - B x)) = coframe L A B t x := by
      simp [coframe]
    rw [he, hx, sub_zero, norm_zero] at h
    have hn : ‖B x‖ ≤ 0 := nonpos_of_mul_nonpos_right h (sub_pos.mpr hlt)
    have hz := norm_le_zero_iff.mp hn
    exact hB (hz.trans B.map_zero.symm)
  intro x y h
  exact sub_eq_zero.mp (hker (x - y) (by rw [map_sub, h, sub_self]))

/-- The two determinants have the same nonzero sign. Their
absolute values can be arbitrarily small. -/
theorem orientation_preserved [FiniteDimensional ℝ E]
    (L : W →L[ℝ] E) (A : W →L[ℝ] W) (B : E →L[ℝ] W)
    (hL : ∀ w, ‖L w‖ ≤ ‖w‖) (hB : Injective B) (b η : ℝ) (hlt : η < b)
    (hang : ∀ x, b * ‖B x‖ ≤ ‖L (B x)‖) (hpert : ∀ w, ‖A w - w‖ ≤ η * ‖w‖) :
    0 < (L.comp B).det * (L.comp (A.comp B)).det := by
  let d := fun t : ℝ => (coframe L A B t).det
  have hc : Continuous d := ContinuousLinearMap.continuous_det.comp
    (continuous_const.add (continuous_id.smul continuous_const))
  have hne (t : ℝ) (ht : t ∈ Icc 0 1) : d t ≠ 0 := by
    have hi := coframe_injective L A B hL hB b η hlt hang hpert ht
    have hker : (coframe L A B t).toLinearMap.ker = ⊥ := LinearMap.ker_eq_bot.mpr hi
    intro h
    exact LinearMap.det_eq_zero_iff_ker_ne_bot.mp h hker
  have hpos : 0 < d 0 * d 1 := by
    by_contra! h
    have hcont : Continuous (fun t => d 0 * d t) := continuous_const.mul hc
    obtain ⟨t, ht, hz⟩ := intermediate_value_Icc' zero_le_one hcont.continuousOn
      (show 0 ∈ Icc (d 0 * d 1) (d 0 * d 0) from ⟨h, mul_self_nonneg _⟩)
    exact (mul_ne_zero (hne _ ⟨le_rfl, zero_le_one⟩) (hne t ht)) hz
  simpa [d, coframe] using hpos

/-- Inverse function theorem on parametrizations centered at each
point. Only continuity at the center is needed of the parametrization
itself. -/
theorem factored_isOpenMap [FiniteDimensional ℝ E]
    {X : Type*} [TopologicalSpace X] (g : X → E) (L : W →L[ℝ] E)
    (hL : ∀ w, ‖L w‖ ≤ ‖w‖) (b η : ℝ) (hlt : η < b)
    (charts : ∀ x : X, ∃ (φ : E → X) (A : W →L[ℝ] W) (B : E →L[ℝ] W),
      φ 0 = x ∧ ContinuousAt φ 0 ∧ Injective B ∧
      (∀ u, b * ‖B u‖ ≤ ‖L (B u)‖) ∧ (∀ w, ‖A w - w‖ ≤ η * ‖w‖) ∧
      HasStrictFDerivAt (g ∘ φ) (L.comp (A.comp B)) 0) :
    IsOpenMap g := by
  refine isOpenMap_iff_nhds_le.mpr fun x => ?_
  obtain ⟨φ, A, B, he, hc, hi, ha, hp, hf⟩ := charts x
  have hinj : Injective (L.comp (A.comp B)) := by
    have h := coframe_injective L A B hL hi b η hlt ha hp (t := 1) ⟨zero_le_one, le_rfl⟩
    simpa [coframe] using h
  have hs : (L.comp (A.comp B)).range = ⊤ :=
    LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp hinj)
  have hv := hf.map_nhds_eq_of_surj hs
  rw [← he]
  calc
    𝓝 (g (φ 0)) = Filter.map (g ∘ φ) (𝓝 0) := hv.symm
    _ = Filter.map g (Filter.map φ (𝓝 0)) := Filter.map_map.symm
    _ ≤ Filter.map g (𝓝 (φ 0)) := Filter.map_mono hc

end SharpLN
