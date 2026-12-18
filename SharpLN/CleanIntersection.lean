module

public import SharpLN.ResidualSheets

@[expose] public section

/-!
# Clean intersection with a modeled graph (§6)

Pull the residual back through an ambient sheet. The
model is composed with its differential. The tangent
space of the zero fiber maps onto the intersection of
the two ambient tangent spaces.
-/

namespace SharpLN.Presentation.LocalSheet

open LN Module Set Filter Function
open scoped Topology

set_option autoImplicit false

noncomputable section

variable {m n k : ℕ} {S T : Set (RealSpace m)} {t : RealSpace m → Submodule ℝ (RealSpace m)}
  {x : RealSpace m} (c : LocalSheet S t k x)
  {f : RealSpace m → RealSpace n} {P : RealSpace m → RealSpace m →L[ℝ] RealSpace n}

theorem pullback_model (hf : ContDiffAt ℝ 1 f x) (hp : ContinuousAt P x) (he : P x = fderiv ℝ f x)
    {M : ℝ} (hM : 0 ≤ M) (hm : ∀ᶠ y in 𝓝 x, ‖fderiv ℝ f y - P y‖ ≤ M*‖f y‖)
    (hr : ∀ y ∈ S, finrank ℝ ((t y).map (P y).toLinearMap) ≤ finrank ℝ ((t x).map (P x).toLinearMap)) :
    Nonempty (RankSlice.Model (f ∘ c.u) c.z) := by
  let A (y) := (P (c.u y)).comp (fderiv ℝ c.u y)
  let N := ‖fderiv ℝ c.u c.z‖+1
  have hc := c.germ.2.1
  have ht : Tendsto c.u (𝓝 c.z) (𝓝 x) := by simpa only [c.eq] using hc.continuousAt.tendsto
  have hd := hc.continuousAt_fderiv one_ne_zero
  have hN : ∀ᶠ y in 𝓝 c.z, ‖fderiv ℝ c.u y‖ < N :=
    hd.norm.eventually_lt continuousAt_const (by unfold N; linarith)
  have ha : ContinuousAt A c.z := (hp.comp_of_eq hc.continuousAt c.eq).clm_comp hd
  have ha' : A c.z = fderiv ℝ (f ∘ c.u) c.z := by
    rw [fderiv_comp c.z (c.eq.symm ▸ hf.differentiableAt one_ne_zero) (hc.differentiableAt one_ne_zero)]
    unfold A; rw [c.eq,he]
  have he' : ∀ᶠ y in 𝓝 c.z, (A y).range = (t (c.u y)).map (P (c.u y)).toLinearMap := by
    filter_upwards [c.model] with y hy
    rw [← hy.2.2]
    exact LinearMap.range_comp _ _
  refine ⟨⟨A,M*N,by unfold N; positivity,ha,ha',?_,?_⟩⟩
  · filter_upwards [ht.eventually (hf.eventually (by simp)),ht.eventually hm,c.model,hN] with y hf hm hc hh
    rw [fderiv_comp y (hf.differentiableAt one_ne_zero) (hc.2.1.differentiableAt one_ne_zero)]
    change ‖_ - (P (c.u y)).comp _‖ ≤ _
    rw [← ContinuousLinearMap.sub_comp]
    refine ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul hm hh.le (norm_nonneg _) (mul_nonneg hM (norm_nonneg _)))).trans_eq ?_
    simp only [comp_apply]; ring
  · filter_upwards [he',c.model] with y hy hc
    rw [hy,he'.self_of_nhds,c.eq]
    exact hr _ hc.1

include c in
theorem clean (hx : x ∈ T)
    (hf : ContDiffAt ℝ 1 f x) (hp : ContinuousAt P x)
    (he : ∀ᶠ y in 𝓝 x, y ∈ S → (y ∈ T ↔ f y = 0))
    {M : ℝ} (hM : 0 ≤ M) (hm : ∀ᶠ y in 𝓝 x, ‖fderiv ℝ f y - P y‖ ≤ M*‖f y‖)
    (hr : ∀ y ∈ S, finrank ℝ ((t y).map (P y).toLinearMap) ≤ finrank ℝ ((t x).map (P x).toLinearMap)) :
    Nonempty (LocalSheet (S ∩ T) (fun y => t y ⊓ (P y).ker) k x) := by
  let F := f ∘ c.u
  have h₀ : f x = 0 := (he.self_of_nhds c.germ.1).mp hx
  have hg : ∀ᶠ y in 𝓝 x, f y = 0 → fderiv ℝ f y = P y := by
    filter_upwards [hm] with y hy hz
    rw [hz,norm_zero,mul_zero] at hy
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hy)
  obtain ⟨d⟩ := c.pullback_model hf hp (hg.self_of_nhds h₀).symm hM hm hr
  have hd : ContDiffAt ℝ 1 F c.z := (c.eq.symm ▸ hf).comp c.z c.germ.2.1
  obtain ⟨b⟩ := d.fiber hd (by simp [c.eq,h₀])
  let u := c.u ∘ b.u
  have hu : u b.z = x := by simp [u,c.eq,b.eq]
  refine ⟨⟨u,b.z,hu,?_,?_⟩⟩
  · intro V hV
    obtain ⟨A,hA,hA'⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (b.back V hV)
    have hs := c.back A hA
    filter_upwards [(nhdsWithin_mono _ inter_subset_left) hs,nhdsWithin_le_nhds he,
      self_mem_nhdsWithin] with y hy he hy'
    obtain ⟨a,ha,hey⟩ := hy
    have hz : F a = 0 := by simpa [F,hey] using (he hy'.1).mp hy'.2
    obtain ⟨v,hv,hv'⟩ := hA' ⟨ha,hz⟩
    exact ⟨v,hv,(congrArg c.u hv').trans hey⟩
  · have h₁ : Tendsto b.u (𝓝 b.z) (𝓝 c.z) := by simpa only [b.eq] using b.germ.2.1.continuousAt.tendsto
    have h₂ : Tendsto u (𝓝 b.z) (𝓝 x) := by
      simpa only [c.eq] using c.germ.2.1.continuousAt.tendsto.comp h₁
    filter_upwards [b.model,h₁.eventually c.model,h₂.eventually hg,h₂.eventually he,
      h₂.eventually (hf.eventually (by simp))] with y hb hc hg he hf
    refine ⟨⟨hc.1,(he hc.1).mpr hb.1⟩,hc.2.1.comp y hb.2.1,?_⟩
    have hdc := hc.2.1.differentiableAt one_ne_zero
    have hdf := hf.differentiableAt one_ne_zero
    have hd : fderiv ℝ (f ∘ c.u) (b.u y) = (P (u y)).comp (fderiv ℝ c.u (b.u y)) := by
      rw [fderiv_comp (b.u y) hdf hdc,show fderiv ℝ f (c.u (b.u y)) = P (u y) from hg hb.1]
    change (fderiv ℝ (c.u ∘ b.u) y).range = t (c.u (b.u y)) ⊓ _
    rw [fderiv_comp y hdc (hb.2.1.differentiableAt one_ne_zero),← hc.2.2]
    have hk := hb.2.2
    rw [hd] at hk
    apply le_antisymm
    · rintro _ ⟨v,rfl⟩
      have h : fderiv ℝ b.u y v ∈ (fderiv ℝ b.u y).range := ⟨v,rfl⟩
      rw [hk] at h
      exact ⟨⟨_,rfl⟩,h⟩
    · rintro _ ⟨⟨w,rfl⟩,hw⟩
      have h : w ∈ (fderiv ℝ b.u y).range := hk.symm ▸ hw
      obtain ⟨v,hv⟩ := h
      exact ⟨v,congrArg (fderiv ℝ c.u (b.u y)) hv⟩

end

end SharpLN.Presentation.LocalSheet
