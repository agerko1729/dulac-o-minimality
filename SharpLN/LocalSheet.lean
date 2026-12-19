module

public import SharpLN.RankSlice

/-!
# Projected neighborhoods and dimension of constant-rank sheets

Each parametrization fills a relative neighborhood and spans the
tangent model at every nearby parameter. It need not be injective.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN.Presentation

open LN Module Set Filter Function
open scoped Topology

noncomputable section

structure LocalSheet {m : ℕ} (S : Set (RealSpace m)) (t : RealSpace m → Submodule ℝ (RealSpace m))
    (k : ℕ) (x : RealSpace m) where
  u : RealSpace k → RealSpace m
  z : RealSpace k
  eq : u z = x
  back : ∀ V ∈ 𝓝 z, u '' V ∈ 𝓝[S] x
  model : ∀ᶠ y in 𝓝 z, u y ∈ S ∧ ContDiffAt ℝ 1 u y ∧ (fderiv ℝ u y).range = t (u y)

namespace LocalSheet

variable {m n k : ℕ} {S : Set (RealSpace m)} {t : RealSpace m → Submodule ℝ (RealSpace m)}
  {x : RealSpace m} (c : LocalSheet S t k x) (p : RealSpace m →L[ℝ] RealSpace n)

theorem germ : x ∈ S ∧ ContDiffAt ℝ 1 c.u c.z ∧ (fderiv ℝ c.u c.z).range = t x := by
  simpa only [c.eq] using c.model.self_of_nhds

theorem projected : ∀ᶠ y in 𝓝 c.z, (fderiv ℝ (p ∘ c.u) y).range = (t (c.u y)).map p.toLinearMap := by
  filter_upwards [c.model] with y hy
  rw [(p.hasFDerivAt.comp y (hy.2.1.differentiableAt one_ne_zero).hasFDerivAt).fderiv, ← hy.2.2]
  exact LinearMap.range_comp _ _

theorem projected_here : (fderiv ℝ (p ∘ c.u) c.z).range = (t x).map p.toLinearMap := by
  simpa only [c.eq] using (c.projected p).self_of_nhds

theorem rank (hr : ∀ y ∈ S, finrank ℝ ((t y).map p.toLinearMap) ≤ finrank ℝ ((t x).map p.toLinearMap)) :
    ∀ᶠ y in 𝓝 c.z, finrank ℝ (fderiv ℝ (p ∘ c.u) y).range ≤ finrank ℝ (fderiv ℝ (p ∘ c.u) c.z).range := by
  filter_upwards [c.model, c.projected p] with y hy he
  rw [he, c.projected_here p]
  exact hr _ hy.1

theorem connected_image {V : Set (RealSpace m)} (hV : V ∈ 𝓝 x) :
    ∃ U ∈ 𝓝 c.z, IsConnected (c.u '' U) ∧ c.u '' U ⊆ S ∩ V := by
  have ht := c.eq ▸ c.germ.2.1.continuousAt.tendsto
  obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.mp (c.model.and (ht.eventually hV))
  refine ⟨Metric.ball _ _, Metric.ball_mem_nhds _ hr, ?_, image_subset_iff.mpr (fun y hy => ⟨(h hy).1.1, (h hy).2⟩)⟩
  exact ((convex_ball _ _).isConnected ⟨_, Metric.mem_ball_self hr⟩).image _
    (fun y hy => (h hy).1.2.1.continuousAt.continuousWithinAt)

include c in
theorem opens (hr : (t x).map p.toLinearMap = ⊤) {V : Set (RealSpace m)} (hV : V ∈ 𝓝 x) :
    ∃ T ∈ 𝓝[S] x, x ∈ T ∧ T ⊆ S ∩ V ∧ IsConnected T ∧ p '' T ∈ 𝓝 (p x) := by
  obtain ⟨U, hU, hc, hs⟩ := c.connected_image hV
  refine ⟨c.u '' U, c.back _ hU, ⟨_, mem_of_mem_nhds hU, c.eq⟩, hs, hc, ?_⟩
  have hd : ContDiffAt ℝ 1 (p ∘ c.u) c.z := p.contDiff.contDiffAt.comp c.z c.germ.2.1
  have ht := (hd.hasStrictFDerivAt one_ne_zero).map_nhds_eq_of_surj ((c.projected_here p).trans hr)
  rw [comp_apply, c.eq] at ht
  rw [← ht, mem_map]
  filter_upwards [hU] with y hy
  exact ⟨_, ⟨y, hy, rfl⟩, rfl⟩

theorem projection_dimension {a : ℕ}
    (hc : ∀ x ∈ S, ∃ k, Nonempty (LocalSheet S t k x))
    (hr : ∀ x ∈ S, finrank ℝ ((t x).map p.toLinearMap) = a) : dimH (p '' S) ≤ a := by
  apply (HereditarilyLindelofSpace.isLindelof S).induction_on (p := fun T => dimH (p '' T) ≤ a)
  · exact fun _ _ h hh => (dimH_mono (image_mono h)).trans hh
  · intro U hU hh
    rw [image_sUnion, dimH_sUnion (hU.image _)]
    exact iSup₂_le fun T ⟨s, hs, he⟩ => he ▸ hh s hs
  · intro x hx
    obtain ⟨k, ⟨c⟩⟩ := hc x hx
    have hd : ContDiffAt ℝ 1 (p ∘ c.u) c.z := p.contDiff.contDiffAt.comp c.z c.germ.2.1
    obtain ⟨V, hv, hd⟩ := RankSlice.dimension_near hd (c.rank p (fun y hy => (hr y hy).le.trans (hr x hx).ge))
    refine ⟨c.u '' V, c.back V hv, ?_⟩
    rwa [image_comp, c.projected_here p, hr _ hx] at hd

end LocalSheet

end

end SharpLN.Presentation
