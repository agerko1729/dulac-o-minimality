module

public import DulacOmin.ResolutionIntegral

@[expose] public section

/-!
# Pullback from the linear saddle

An orbital homeomorphism into an open square induces a continuous
open first integral. Preservation of leaves is used only in the
forward direction. The two local foliations may have opposite
orientations.
-/

noncomputable section
open Set Filter Function Topology Dulac Dulac.Surface
namespace DulacOmin.Resolution

def linearSaddle (p : Plane) : Plane := (p.1, -p.2)
def xy (p : Plane) : ℝ := p.1 * p.2

theorem xy_cont : Continuous xy := continuous_fst.mul continuous_snd

theorem xy_open : IsOpenMap xy := by
  intro A ha
  have h₁ (x y : ℝ) (hx : x ≠ 0) (hm : (x, y) ∈ A) : xy '' A ∈ 𝓝 (x * y) := by
    have hc : Continuous (fun z : ℝ => (x, z / x)) := continuous_const.prodMk (continuous_id.div_const _)
    have he : ∀ᶠ z in 𝓝 (x * y), (x, z / x) ∈ A := by
      apply hc.continuousAt.tendsto.eventually
      simpa [hx] using ha.mem_nhds hm
    exact he.mono fun z hz => ⟨(x, z / x), hz, mul_div_cancel₀ _ hx⟩
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨⟨x, y⟩, hm, rfl⟩
  change xy '' A ∈ 𝓝 (x * y)
  rcases ne_or_eq x 0 with hx | rfl
  · exact h₁ x y hx hm
  rcases ne_or_eq y 0 with hy | rfl
  · have hc : Continuous (fun z : ℝ => (z / y, y)) := (continuous_id.div_const _).prodMk continuous_const
    have he : ∀ᶠ z in 𝓝 (0 * y), (z / y, y) ∈ A := by
      apply hc.continuousAt.tendsto.eventually
      simpa using ha.mem_nhds hm
    exact he.mono fun z hz => ⟨(z / y, y), hz, div_mul_cancel₀ _ hy⟩
  have he : ∀ᶠ x in 𝓝 (0 : ℝ), (x, 0) ∈ A :=
    (continuousAt_id.prodMk continuousAt_const).tendsto.eventually (ha.mem_nhds hm)
  obtain ⟨u, hu, hmem⟩ := ((show ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < x from eventually_mem_nhdsWithin).and
    (he.filter_mono nhdsWithin_le_nhds)).exists
  simpa using h₁ u 0 hu.ne' hmem

variable {U W : Set Plane} {V : Plane → Plane} {x y : Plane}

theorem xy_run (h : Runs linearSaddle W x y) : xy x = xy y := by
  obtain ⟨a, γ, ha, rfl, rfl, hγ⟩ := h
  have hd (t) (ht : t ∈ Icc 0 a) : HasDerivAt (xy ∘ γ) 0 t := by
    have h₁ := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hγ t ht).1
    have h₂ := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hγ t ht).1
    refine (h₁.mul h₂).congr_deriv ?_
    simp [linearSaddle]
  exact (constant_of_has_deriv_right_zero (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t (Ico_subset_Icc_self ht)).hasDerivWithinAt) a (right_mem_Icc.mpr ha.le)).symm

theorem xy_leaf (h : Tangency.SameLeaf linearSaddle W x y) : xy x = xy y := by
  rcases h with rfl | h | h
  · rfl
  · exact xy_run h
  · exact (xy_run h).symm

/-- Only the leaf preservation part of orbital equivalence is used. -/
def OrbitalChart (V : Plane → Plane) (U W : Set Plane) (e : U ≃ₜ W) : Prop :=
  ∀ x y : U, Runs V U x y → Tangency.SameLeaf linearSaddle W (e x) (e y)

def chartIntegral (e : U ≃ₜ W) (x : Plane) : ℝ := by
  classical
  exact if h : x ∈ U then xy (e ⟨x, h⟩) else 0

theorem chartIntegral_val (e : U ≃ₜ W) (x : U) : chartIntegral e x = xy (e x) := by
  simp [chartIntegral, x.property]

theorem OrbitalChart.integral {e : U ≃ₜ W} (h : OrbitalChart V U W e)
    (hu : IsOpen U) (hw : IsOpen W) (ha : AnalyticOnNhd ℝ V U) :
    FirstIntegral V U (chartIntegral e) := by
  have he : chartIntegral e ∘ (Subtype.val : U → Plane) = xy ∘ Subtype.val ∘ e :=
    funext (chartIntegral_val e)
  have hm (x : U) : map (chartIntegral e) (𝓝 x.val) = 𝓝 (chartIntegral e x.val) := by
    have h₁ : map (Subtype.val : U → Plane) (𝓝 x) = 𝓝 x.val := by
      rw [map_nhds_subtype_val, hu.nhdsWithin_eq x.property]
    have h₂ : map (Subtype.val : W → Plane) (𝓝 (e x)) = 𝓝 (e x).val := by
      rw [map_nhds_subtype_val, hw.nhdsWithin_eq (e x).property]
    rw [← h₁, map_map, he, ← map_map, ← map_map, e.map_nhds_eq, h₂, chartIntegral_val]
    exact xy_open.map_nhds_eq xy_cont.continuousAt
  refine ⟨hu, ha, fun x hx => ?_, fun x hx _ => hm ⟨x, hx⟩, ?_⟩
  · have hc : ContinuousAt (chartIntegral e) x := (hm ⟨x, hx⟩).le
    exact hc.continuousWithinAt
  intro x y hxy
  let x' : U := ⟨x, hxy.start⟩
  let y' : U := ⟨y, hxy.stop⟩
  exact (chartIntegral_val e x').trans ((xy_leaf (h x' y' hxy)).trans (chartIntegral_val e y').symm)

end DulacOmin.Resolution
