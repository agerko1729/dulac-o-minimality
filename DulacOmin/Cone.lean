module

public import DulacOmin.TangentPaths

@[expose] public section

/-!
# Two monotone passages suffice near a saddle

This is the cone argument of *A common o-minimal structure for Dulac maps and
first returns*. The scalar first-exit proof adapts
`Dulac.Collar.crossing` and
[`Dulac.SeparatedSides.at_most_one`](https://github.com/agerko1729/hilbert-16-uniform/blob/b415e7ba0ec3fc30b65fb2a4bc1564c7a0f9f2b2/Dulac/Dynamics/Crossing.lean).
The trajectory and positive-time conventions are those of `Dulac.Surface.Runs`.
-/

noncomputable section

open Set Filter Function Dulac Dulac.Surface
open scoped Topology

namespace DulacOmin.Cone

variable {V : Plane → Plane} {H K : Set Plane} {x y : Plane}

def Gap (V : Plane → Plane) (H : Set Plane) : Prop :=
  ∀ w ∈ H, let D := fderiv ℝ V w
    |(D (0, 1)).1 - (D (1, 0)).2| < (D (1, 0)).1 - (D (0, 1)).2

def regular (V : Plane → Plane) (H : Set Plane) : Set Plane := {w | w ∈ H ∧ V w ≠ 0}
def Rx (V : Plane → Plane) (H : Set Plane) := Runs V {w | w ∈ H ∧ (V w).1 ≠ 0}
def Ry (V : Plane → Plane) (H : Set Plane) := Runs V {w | w ∈ H ∧ (V w).2 ≠ 0}

theorem runs_mono (h : Runs V H x y) (hk : H ⊆ K) : Runs V K x y := by
  obtain ⟨T, u, hT, hx, hy, hu⟩ := h
  exact ⟨T, u, hT, hx, hy, fun t ht => ⟨(hu _ ht).1, hk (hu _ ht).2⟩⟩

theorem Rx.regular (h : Rx V H x y) : Runs V (regular V H) x y :=
  runs_mono h fun _ hm => ⟨hm.1, fun he => hm.2 (congrArg Prod.fst he)⟩

theorem Ry.regular (h : Ry V H x y) : Runs V (regular V H) x y :=
  runs_mono h fun _ hm => ⟨hm.1, fun he => hm.2 (congrArg Prod.snd he)⟩

theorem subarc {u : ℝ → Plane} {a b : ℝ} (h : a < b)
    (hu : ∀ t ∈ Icc a b, HasDerivAt u (V (u t)) t ∧ u t ∈ H) :
    Runs V H (u a) (u b) := by
  refine ⟨b - a, fun t => u (t + a), sub_pos.mpr h, by simp, by simp, ?_⟩
  intro t ht
  obtain ⟨h₁, h₂⟩ := hu (t + a) ⟨by linarith [ht.1], by linarith [ht.2]⟩
  exact ⟨h₁.comp_add_const t a, h₂⟩

/-- On an interval, if every zero has positive derivative the function
stays positive strictly after any nonnegative value. -/
theorem positive_after {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hc : ContinuousOn f (Icc a b))
    (hd : ∀ t ∈ Icc a b, f t = 0 → ∃ d, 0 < d ∧ HasDerivAt f d t)
    (ha : 0 ≤ f a) : 0 < f b := by
  have side (t) (ht : t ∈ Icc a b) (hz : f t = 0) :
      ∀ᶠ u in 𝓝 t, (t < u → 0 < f u) ∧ (u < t → f u < 0) := by
    obtain ⟨d, hp, hder⟩ := hd t ht hz
    filter_upwards [eventually_nhdsWithin_iff.mp (hder.tendsto_slope.eventually_const_lt hp)]
      with u hu
    constructor
    · intro hlt
      simpa [hz] using (slope_pos_iff_of_le hlt.le).mp (hu hlt.ne')
    intro hlt
    have hh := (slope_pos_iff_of_le hlt.le).mp (slope_comm f t u ▸ hu hlt.ne)
    rw [hz] at hh
    exact hh
  have hstart : ∃ s ∈ Ico a b, 0 < f s := by
    rcases ha.eq_or_lt with h | h
    · have he : ∀ᶠ u in 𝓝[>] a, u ∈ Ico a b ∧ 0 < f u := by
        filter_upwards [Ioo_mem_nhdsGT hab, (side a (left_mem_Icc.mpr hab.le) h.symm
          ).filter_mono nhdsWithin_le_nhds] with u hu hs
        exact ⟨⟨hu.1.le, hu.2⟩, hs.1 hu.1⟩
      exact he.exists
    exact ⟨a, ⟨le_rfl, hab⟩, h⟩
  obtain ⟨s, hs, hpos⟩ := hstart
  by_contra! hneg
  let S := Icc s b ∩ f ⁻¹' Iic 0
  have hsub : Icc s b ⊆ Icc a b := Icc_subset_Icc_left hs.1
  have hS : IsCompact S := isCompact_Icc.of_isClosed_subset
    ((hc.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic)
    inter_subset_left
  obtain ⟨t, ht, hm⟩ := hS.exists_isLeast ⟨b, ⟨hs.2.le, le_rfl⟩, hneg⟩
  have hst : s < t := ht.1.1.lt_of_ne fun h => hpos.not_ge (by simpa [← h] using ht.2)
  have hz : f t = 0 := by
    obtain ⟨v, hv, he⟩ := intermediate_value_Icc' hst.le
      (hc.mono (Icc_subset_Icc hs.1 ht.1.2)) (show 0 ∈ Icc (f t) (f s) from ⟨ht.2, hpos.le⟩)
    have ht' : t ≤ v := hm ⟨⟨hv.1, hv.2.trans ht.1.2⟩, he.le⟩
    exact (congrArg f (le_antisymm ht' hv.2)).trans he
  obtain ⟨v, hv, hh⟩ := ((show ∀ᶠ v in 𝓝[<] t, v ∈ Ioo s t from Ioo_mem_nhdsLT hst).and
    ((side t (hsub ht.1) hz).filter_mono nhdsWithin_le_nhds)).exists
  exact hv.2.not_ge (hm ⟨⟨hv.1.le, hv.2.le.trans ht.1.2⟩, (hh.2 hv.2).le⟩)

def imbalance (v : Plane) : ℝ := v.1 ^ 2 - v.2 ^ 2

private theorem horizontal {v : Plane} (hn : v ≠ 0) (hh : 0 ≤ imbalance v) : v.1 ≠ 0 := by
  intro hz
  apply hn
  apply Prod.ext hz
  change v.2 = 0
  rw [imbalance, hz] at hh
  nlinarith

private theorem vertical {v : Plane} (hn : v ≠ 0) (hh : imbalance v ≤ 0) : v.2 ≠ 0 := by
  intro hz
  apply hn
  refine Prod.ext ?_ hz
  change v.1 = 0
  rw [imbalance, hz] at hh
  nlinarith

private theorem gap_positive (D : Plane →L[ℝ] Plane) (v : Plane)
    (hg : |(D (0, 1)).1 - (D (1, 0)).2| < (D (1, 0)).1 - (D (0, 1)).2)
    (hn : v ≠ 0) (hz : imbalance v = 0) :
    0 < 2 * v.1 * (D v).1 - 2 * v.2 * (D v).2 := by
  have hv : 0 < 2 * v.1 ^ 2 := mul_pos (by norm_num) (sq_pos_of_ne_zero (horizontal hn hz.ge))
  have hd : D v = v.1 • D (1, 0) + v.2 • D (0, 1) := by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    ext <;> simp
  obtain ⟨hl, hr⟩ := abs_lt.mp hg
  rw [hd]
  change 0 < 2 * v.1 * (v.1 * (D (1, 0)).1 + v.2 * (D (0, 1)).1) -
    2 * v.2 * (v.1 * (D (1, 0)).2 + v.2 * (D (0, 1)).2)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (sub_eq_zero.mp hz).symm with h | h
  · rw [h]
    have hp := mul_pos hv (sub_pos.mpr hl)
    nlinarith only [hp]
  rw [h]
  have hp := mul_pos hv (sub_pos.mpr hr)
  nlinarith only [hp]

theorem crossing {u : ℝ → Plane} {t : ℝ} (hV : AnalyticOnNhd ℝ V univ) (hg : Gap V H)
    (hu : HasDerivAt u (V (u t)) t) (ht : u t ∈ regular V H)
    (hz : imbalance (V (u t)) = 0) :
    ∃ d, 0 < d ∧ HasDerivAt (imbalance ∘ V ∘ u) d t := by
  have hd := (hV (u t) (mem_univ _)).differentiableAt.hasFDerivAt.comp_hasDerivAt t hu
  let v := V (u t)
  let D := fderiv ℝ V (u t)
  refine ⟨2 * v.1 * (D v).1 - 2 * v.2 * (D v).2, gap_positive D v (hg _ ht.1) ht.2 hz, ?_⟩
  have h₁ := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hd
  have h₂ := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hd
  refine ((h₁.pow 2).sub (h₂.pow 2)).congr_deriv ?_
  simp [v, D]

/-- If both pieces are required the switch is from vertical to horizontal.
The two endpoint signs rule out a mixed closed segment. -/
theorem classify (hV : AnalyticOnNhd ℝ V univ) (hg : Gap V H) (h : Runs V (regular V H) x y) :
    Rx V H x y ∨ Ry V H x y ∨
      (imbalance (V x) < 0 ∧ 0 < imbalance (V y) ∧ ∃ z, Ry V H x z ∧ Rx V H z y) := by
  obtain ⟨T, u, hT, rfl, rfl, hu⟩ := h
  let f := imbalance ∘ V ∘ u
  have hc : ContinuousOn f (Icc 0 T) := by
    intro t ht
    have hv := (hV _ (mem_univ _)).continuousAt.comp (hu t ht).1.continuousAt
    exact ((hv.fst.pow 2).sub (hv.snd.pow 2)).continuousWithinAt
  have hmono {a b} (ha : 0 ≤ a) (hb : b ≤ T) (hab : a < b) (hstart : 0 ≤ f a) :
      0 < f b := by
    have hs := Icc_subset_Icc ha hb
    exact positive_after hab (hc.mono hs)
      (fun t ht => crossing hV hg (hu _ (hs ht)).1 (hu _ (hs ht)).2) hstart
  have hx {a} (ha : 0 ≤ a) (hb : a < T) (hh : 0 ≤ f a) : Rx V H (u a) (u T) := by
    apply subarc hb
    intro t ht
    have h := hu t ⟨ha.trans ht.1, ht.2⟩
    have hp : 0 ≤ f t := ht.1.eq_or_lt.elim (fun he => he ▸ hh)
      (fun he => (hmono ha ht.2 he hh).le)
    exact ⟨h.1, h.2.1, horizontal h.2.2 hp⟩
  have hy {b} (ha : 0 < b) (hb : b ≤ T) (hh : f b ≤ 0) : Ry V H (u 0) (u b) := by
    apply subarc ha
    intro t ht
    have h := hu t ⟨ht.1, ht.2.trans hb⟩
    have hp : f t ≤ 0 := ht.2.eq_or_lt.elim (fun he => he.symm ▸ hh)
      (fun he => le_of_not_gt fun h' => hh.not_gt (hmono ht.1 hb he h'.le))
    exact ⟨h.1, h.2.1, vertical h.2.2 hp⟩
  rcases le_or_gt 0 (f 0) with h₀ | h₀
  · exact .inl (hx le_rfl hT h₀)
  rcases le_or_gt (f T) 0 with he | he
  · exact .inr (.inl (hy hT le_rfl he))
  obtain ⟨s, hs, hz⟩ := intermediate_value_Icc hT.le hc ⟨h₀.le, he.le⟩
  have hs' : 0 < s := hs.1.lt_of_ne (fun h => h₀.ne ((congrArg f h).trans hz))
  have hs'' : s < T := hs.2.lt_of_ne (fun h => he.ne' ((congrArg f h.symm).trans hz))
  exact .inr (.inr ⟨h₀, he, u s, hy hs' hs.2 hz.le, hx hs.1 hs'' hz.ge⟩)

theorem two_arc (hV : AnalyticOnNhd ℝ V univ) (hg : Gap V H) :
    Runs V (regular V H) x y ↔ Rx V H x y ∨ Ry V H x y ∨ ∃ z, Ry V H x z ∧ Rx V H z y := by
  constructor
  · intro h
    exact (classify hV hg h).imp_right (fun k => k.imp_right fun k' => k'.2.2)
  rintro (h | h | ⟨z, h, k⟩)
  · exact h.regular
  · exact h.regular
  exact h.regular.trans k.regular

theorem no_loop (hV : AnalyticOnNhd ℝ V univ) (hg : Gap V H) : ¬Runs V (regular V H) x x := by
  intro h
  have hc := continuousOn_univ.mp hV.continuousOn
  rcases classify hV hg h with h | h | h
  · have hh := (Tangency.forward_sign h hc (ContinuousLinearMap.fst ℝ ℝ ℝ) fun _ hw => hw.2).1
    simp at hh
  · have hh := (Tangency.forward_sign h hc (ContinuousLinearMap.snd ℝ ℝ ℝ) fun _ hw => hw.2).1
    simp at hh
  exact h.1.not_gt h.2.1

/-- The endpoint lies in the outgoing section and the whole open time
interval avoids that section. An initial point on the section is allowed. -/
def FirstHit (V : Plane → Plane) (K S : Set Plane) (x y : Plane) : Prop :=
  y ∈ S ∧ ∃ (T : ℝ) (u : ℝ → Plane), 0 < T ∧ u 0 = x ∧ u T = y ∧
    (∀ t ∈ Icc 0 T, HasDerivAt u (V (u t)) t ∧ u t ∈ K) ∧
    ∀ t ∈ Ioo 0 T, u t ∉ S

/-- Excluding an intermediate section point by two positive-time passages
is exact when the containing set admits no positive-time closed trajectories. -/
theorem firstHit_iff (hV : AnalyticOnNhd ℝ V univ) (hn : ∀ w, ¬Runs V K w w) (S : Set Plane) :
    FirstHit V K S x y ↔ y ∈ S ∧ Runs V K x y ∧
      ¬∃ z ∈ S, Runs V K x z ∧ Runs V K z y := by
  constructor
  · rintro ⟨hy, T, u, hT, h₀, h₁, hu, ha⟩
    refine ⟨hy, ⟨T, u, hT, h₀, h₁, hu⟩, ?_⟩
    rintro ⟨z, hz, ⟨L, v, hL, k₀, k₁, hv⟩, hzy⟩
    let F := fun w : ℝ × Plane => V w.2
    have H (t) (ht : t ∈ Icc 0 (min T L)) : GermFlow.Solution F 0 u t :=
      ⟨(hu _ ⟨ht.1, ht.2.trans (min_le_left ..)⟩).1,
        (hV _ (mem_univ _)).comp_of_eq analyticAt_snd rfl⟩
    have G (t) (ht : t ∈ Icc 0 (min T L)) : GermFlow.Solution F 0 v t :=
      ⟨(hv _ ⟨ht.1, ht.2.trans (min_le_right ..)⟩).1,
        (hV _ (mem_univ _)).comp_of_eq analyticAt_snd rfl⟩
    have he := GermFlow.Solution.unique H G (h₀.trans k₀.symm)
      (right_mem_Icc.mpr (le_min hT.le hL.le))
    rcases lt_trichotomy L T with hlt | rfl | hgt
    · rw [min_eq_right hlt.le, k₁] at he
      exact ha _ ⟨hL, hlt⟩ (he.symm ▸ hz)
    · rw [min_self, h₁, k₁] at he
      exact hn y (he.symm ▸ hzy)
    rw [min_eq_left hgt.le, h₁] at he
    have hyz := subarc hgt (fun _ ht => hv _ ⟨hT.le.trans ht.1, ht.2⟩)
    rw [← he, k₁] at hyz
    exact hn y (hyz.trans hzy)
  rintro ⟨hy, ⟨T, u, hT, hx, he, hu⟩, h⟩
  refine ⟨hy, T, u, hT, hx, he, hu, ?_⟩
  intro t ht hm
  have hl := subarc ht.1 (fun _ hs => hu _ ⟨hs.1, hs.2.trans ht.2.le⟩)
  have hr := subarc ht.2 (fun _ hs => hu _ ⟨ht.1.le.trans hs.1, hs.2⟩)
  rw [hx] at hl
  rw [he] at hr
  exact h ⟨u t, hm, hl, hr⟩

end DulacOmin.Cone
