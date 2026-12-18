module
public import PuiseuxNormalized

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Speissegger.Puiseux
set_option autoImplicit false

variable {X : Type} {l : Ultrafilter X} {x y : X → ℝ} {v : ℝ}

/-- A real ultrafilter quantity has a finite limit or escapes in modulus. -/
theorem finite_or_inverse (f : X → ℝ) :
    (∃ t, Tendsto f l (𝓝 t)) ∨ Tendsto (fun z => (f z)⁻¹) l (𝓝 0) := by
  by_cases h : ∀ᶠ z in (l : Filter X), f z ∈ Icc (-1) 1
  · obtain ⟨t,_,ht⟩ := isCompact_Icc.ultrafilter_le_nhds' (l.map f) h
    exact .inl ⟨t,ht⟩
  have hh : ∀ᶠ z in (l : Filter X), (f z)⁻¹ ∈ Icc (-1:ℝ) 1 := by
    filter_upwards [Ultrafilter.eventually_not.mpr h] with z hz
    have ha : 1 ≤ |f z| := le_of_not_ge fun h => hz (abs_le.mp h)
    apply abs_le.mp
    rw [abs_inv]
    exact inv_le_one_of_one_le₀ ha
  obtain ⟨t,_,ht⟩ := isCompact_Icc.ultrafilter_le_nhds' (l.map (fun z => (f z)⁻¹)) hh
  change Tendsto (fun z => (f z)⁻¹) l (𝓝 t) at ht
  by_cases hn : t = 0
  · exact .inr (hn ▸ ht)
  exact .inl ⟨t⁻¹,by simpa using ht.inv₀ hn⟩

theorem not_comparable (hx : Tendsto x l (𝓝[>] 0)) (hy : Tendsto y l (𝓝 v))
    (he : ∀ b, Germ b → ∀ᶠ z in (l : Filter X), y z ≠ b (x z))
    (h : ¬ Comparable l x y) :
    ∃ b σ, Conv b v ∧ (σ = 1 ∨ σ = -1) ∧ Separated l x (fun z => σ * (y z-b (x z))) := by
  unfold Comparable at h
  push Not at h
  obtain ⟨b,hb,h⟩ := h
  have uniq {r : ℚ} {t : ℝ} (ht : Tendsto (affine x y b r) l (𝓝 t)) : t = 0 :=
    by_contra fun hn => h r t hn ht
  have hc : ∃ t, Conv b t := by
    rcases hb.leading with h₀ | ⟨ν,w,B,hw,hB,hi⟩
    · exact ⟨0,(Conv.const 0).congr (EventuallyEq.symm h₀)⟩
    by_cases hv : 0 ≤ ν
    · exact ⟨_,(hB.scale hv).congr (EventuallyEq.symm hi)⟩
    have hr := (H_lim (neg_pos.mpr (lt_of_not_ge hv))).comp hx
    have hi' : Tendsto (affine x y b ν) l (𝓝 (v*0-w)) := by
      apply ((hy.mul hr).sub (hB.limit.comp hx)).congr'
      filter_upwards [hx.eventually hi,hx.eventually self_mem_nhdsWithin] with z hi hx
      simp only [Function.comp_apply,affine,H_neg hx,hi]
      field_simp [H_ne hx]
    exact (hw (by linarith [uniq hi'])).elim
  obtain ⟨w,hc⟩ := hc
  have ht : Tendsto (affine x y b 0) l (𝓝 (v-w)) := by
    unfold affine
    simpa using hy.sub (hc.limit.comp hx)
  have hv : w = v := by linarith [uniq ht]
  subst w
  obtain ⟨σ,hs,hpos⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      ∀ᶠ z in (l : Filter X), 0 < σ * (y z-b (x z)) := by
    by_cases h : ∀ᶠ z in (l : Filter X), b (x z) < y z
    · exact ⟨1,.inl rfl,h.mono fun _ e => by linarith⟩
    refine ⟨-1,.inr rfl,?_⟩
    filter_upwards [Ultrafilter.eventually_not.mpr h,he b hb] with z hz hn
    linarith [lt_of_le_of_ne (le_of_not_gt hz) hn]
  refine ⟨b,σ,hc,hs,hpos,by simpa using (hy.sub (hc.limit.comp hx)).const_mul σ,fun r => ?_⟩
  rcases finite_or_inverse (l := l) (affine x y b r) with ⟨t,h⟩ | h
  · left
    simpa [affine,uniq h,mul_div_assoc] using h.const_mul σ
  right
  simpa [affine,div_eq_mul_inv,mul_inv_rev,mul_assoc] using h.mul_const σ⁻¹

end Speissegger.Puiseux
