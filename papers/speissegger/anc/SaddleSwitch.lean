module
public import SaddleQuestion
public import DulacOmin.Cone
public import DulacOmin.ReturnChain

/-! The two-leg test adapts the switch calculation in DulacOmin.Cone (0BSD)
to local fields and to an independent open-time mask. -/

@[expose] public section
noncomputable section
open Set Dulac DulacOmin DulacOmin.Cone
namespace Speissegger.Saddle
set_option autoImplicit false

private theorem xne {v : Plane} (hv : v ≠ 0) (hs : 0 ≤ imbalance v) : v.1 ≠ 0 := by
  intro hz
  apply hv
  refine Prod.ext hz ?_
  change v.2 = 0
  rw [imbalance,hz] at hs
  nlinarith

private theorem yne {v : Plane} (hv : v ≠ 0) (hs : imbalance v ≤ 0) : v.2 ≠ 0 := by
  intro hz
  apply hv
  refine Prod.ext ?_ hz
  change v.1 = 0
  rw [imbalance,hz] at hs
  nlinarith

private theorem positive (D : Plane →L[ℝ] Plane) (v : Plane)
    (hg : |(D (0,1)).1 - (D (1,0)).2| < (D (1,0)).1 - (D (0,1)).2)
    (hn : v ≠ 0) (hz : imbalance v = 0) :
    0 < 2 * v.1 * (D v).1 - 2 * v.2 * (D v).2 := by
  have hv : 0 < 2 * v.1 ^ 2 := mul_pos (by norm_num) (sq_pos_of_ne_zero (xne hn hz.ge))
  have hd : D v = v.1 • D (1, 0) + v.2 • D (0, 1) := by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    ext <;> simp
  obtain ⟨hl, hr⟩ := abs_lt.mp hg
  rw [hd]
  change 0 < 2 * v.1 * (v.1 * (D (1,0)).1 + v.2 * (D (0,1)).1) -
    2 * v.2 * (v.1 * (D (1,0)).2 + v.2 * (D (0,1)).2)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (sub_eq_zero.mp hz).symm with h | h
  · rw [h]
    nlinarith only [mul_pos hv (sub_pos.mpr hl)]
  rw [h]
  nlinarith only [mul_pos hv (sub_pos.mpr hr)]

/-- Depth one means either one positive leg or two joined positive legs. -/
theorem split {X : Plane → Plane} {U H : Set Plane} {T : ℝ} {u : ℝ → Plane}
    (ha : ∀ z ∈ U, DifferentiableAt ℝ X z) (hg : Gap X U)
    (h : Returns.Segment X H u 0 T) (hi : ∀ t ∈ Icc 0 T, u t ∈ U) :
    Returns.Chain X H 1 (u 0) (u T) := by
  let f := imbalance ∘ X ∘ u
  let d (t : ℝ) := fderiv ℝ X (u t) (X (u t))
  have hd (t : ℝ) (ht : t ∈ Icc 0 T) : HasDerivAt f
      (2 * (X (u t)).1 * (d t).1 - 2 * (X (u t)).2 * (d t).2) t := by
    have k := (ha _ (hi t ht)).hasFDerivAt.comp_hasDerivAt t (h.deriv t ht)
    have k₁ := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t k
    have k₂ := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t k
    refine ((k₁.pow 2).sub (k₂.pow 2)).congr_deriv ?_
    simp [d]
  have hc : ContinuousOn f (Icc 0 T) := fun t ht => (hd t ht).continuousAt.continuousWithinAt
  have after {a b : ℝ} (h₀ : 0 ≤ a) (h₁ : b ≤ T) (hab : a < b) (hf : 0 ≤ f a) :
      0 < f b := by
    have hs := Icc_subset_Icc h₀ h₁
    refine Cone.positive_after hab (hc.mono hs) ?_ hf
    intro t ht he
    exact ⟨_,positive _ _ (hg _ (hi t (hs ht))) (h.regular t (hs ht)) he,hd t (hs ht)⟩
  have hx {a} (h₀ : 0 ≤ a) (h₁ : a < T) (hf : 0 ≤ f a) :
      Returns.Leg X H (u a) (u T) := by
    apply (h.restrict h₀ h₁ le_rfl).leg true
    intro t ht
    apply xne (h.regular t ⟨h₀.trans ht.1,ht.2⟩)
    change 0 ≤ f t
    exact ht.1.eq_or_lt.elim (fun he => he ▸ hf) (fun he => (after h₀ ht.2 he hf).le)
  have hy {b} (h₀ : 0 < b) (h₁ : b ≤ T) (hf : f b ≤ 0) :
      Returns.Leg X H (u 0) (u b) := by
    apply (h.restrict le_rfl h₀ h₁).leg false
    intro t ht
    apply yne (h.regular t ⟨ht.1,ht.2.trans h₁⟩)
    change f t ≤ 0
    exact ht.2.eq_or_lt.elim (fun he => he.symm ▸ hf)
      (fun he => le_of_not_gt fun hh => hf.not_gt (after ht.1 h₁ he hh.le))
  rcases le_or_gt 0 (f 0) with hf | hf
  · exact .inl (hx le_rfl h.lt hf)
  rcases le_or_gt (f T) 0 with ht | ht
  · exact .inl (hy h.lt le_rfl ht)
  obtain ⟨s,hs,hz⟩ := intermediate_value_Icc h.lt.le hc ⟨hf.le,ht.le⟩
  have h₀ : 0 < s := hs.1.lt_of_ne fun he => hf.ne ((congrArg f he).trans hz)
  have h₁ : s < T := hs.2.lt_of_ne fun he => ht.ne' ((congrArg f he.symm).trans hz)
  exact .inr ⟨u s,h.inside s ⟨h₀,h₁⟩,hy h₀ hs.2 hz.le,hx hs.1 h₁ hz.ge⟩

end Speissegger.Saddle
