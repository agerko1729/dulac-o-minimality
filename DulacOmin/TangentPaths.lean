module

public import DulacOmin.Tangency
public import DulacOmin.TangentBoxes
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Topology.LocallyConstant.Basic

@[expose] public section

/-!
# Recovering trajectory segments from tangent paths

The containing set need not be open. The argument keeps every point of
the recovered solution in this set, using the intermediate value theorem
in flow-box time. This is useful for passages confined to a section or
to a moving, possibly non-open, region.

We use the analytic uniqueness, trajectory concatenation and flow-box
constructions of the Dulac and Hilbert16 projects. The time shift and
uniqueness steps follow
[`Dulac.Surface.Runs.trans`](https://github.com/agerko1729/hilbert-16-uniform/blob/b415e7ba0ec3fc30b65fb2a4bc1564c7a0f9f2b2/Dulac/Dynamics/Transitions.lean)
and `Hilbert16.Holonomy.arc`. The argument follows the tangent-path
lemma of *A common o-minimal structure for Dulac maps and first returns*.
-/

noncomputable section

open Set Filter Function Dulac Dulac.Surface Hilbert16 Hilbert16.Assembly Hilbert16.Holonomy
open scoped Topology

namespace DulacOmin.Tangency

variable {V : Plane → Plane} {K : Set Plane} {x y z : Plane} {a b : ℝ}

/-- Reachability within the prescribed set, allowing either time direction or
zero elapsed time. -/
def SameLeaf (V : Plane → Plane) (K : Set Plane) (x y : Plane) : Prop :=
  x = y ∨ Runs V K x y ∨ Runs V K y x

theorem SameLeaf.symm (h : SameLeaf V K x y) : SameLeaf V K y x :=
  h.imp Eq.symm Or.symm

theorem SameLeaf.neg (h : SameLeaf V K x y) : SameLeaf (-V) K x y :=
  h.imp id fun h' => (h'.imp reverse_run reverse_run).symm

private theorem suffix {u : ℝ → Plane} (h : a ≤ b)
    (hu : ∀ t ∈ Icc a b, HasDerivAt u (V (u t)) t ∧ u t ∈ K) :
    SameLeaf V K (u a) (u b) := by
  rcases h.eq_or_lt with rfl | hab
  · exact .inl rfl
  refine .inr (.inl ⟨b - a, fun t => u (t + a), sub_pos.mpr hab, by simp, by simp, ?_⟩)
  intro t ht
  obtain ⟨h₁, h₂⟩ := hu (t + a) ⟨by linarith [ht.1], by linarith [ht.2]⟩
  exact ⟨h₁.comp_add_const t a, h₂⟩

private theorem same_start (ha : AnalyticOnNhd ℝ V K)
    (h : Runs V K x y) (k : Runs V K x z) : SameLeaf V K y z := by
  obtain ⟨a, u, h₁, h₂, h₃, hu⟩ := h
  obtain ⟨b, v, k₁, k₂, k₃, hv⟩ := k
  let F := fun w : ℝ × Plane => V w.2
  have H (t) (ht : t ∈ Icc 0 (min a b)) : GermFlow.Solution F 0 u t :=
    ⟨(hu _ ⟨ht.1, ht.2.trans (min_le_left ..)⟩).1,
      (ha _ (hu _ ⟨ht.1, ht.2.trans (min_le_left ..)⟩).2).comp_of_eq analyticAt_snd rfl⟩
  have G (t) (ht : t ∈ Icc 0 (min a b)) : GermFlow.Solution F 0 v t :=
    ⟨(hv _ ⟨ht.1, ht.2.trans (min_le_right ..)⟩).1,
      (ha _ (hv _ ⟨ht.1, ht.2.trans (min_le_right ..)⟩).2).comp_of_eq analyticAt_snd rfl⟩
  have he := GermFlow.Solution.unique H G (h₂.trans k₂.symm)
    (right_mem_Icc.mpr (le_min h₁.le k₁.le))
  rcases le_total a b with hab | hba
  · rw [min_eq_left hab, h₃] at he
    rw [he, ← k₃]
    exact suffix hab (fun _ ht => hv _ ⟨h₁.le.trans ht.1, ht.2⟩)
  rw [min_eq_right hba, k₃] at he
  rw [← he, ← h₃]
  exact (suffix hba (fun _ ht => hu _ ⟨k₁.le.trans ht.1, ht.2⟩)).symm

theorem SameLeaf.trans_on (h : SameLeaf V K x y) (k : SameLeaf V K y z)
    (ha : AnalyticOnNhd ℝ V K) : SameLeaf V K x z := by
  rcases h with rfl | h | h
  · exact k
  · rcases k with rfl | k | k
    · exact .inr (.inl h)
    · exact .inr (.inl (h.trans k))
    simpa using (same_start ha.neg (reverse_run h) (reverse_run k)).neg
  rcases k with rfl | k | k
  · exact .inr (.inr h)
  · exact same_start ha h k
  exact .inr (.inr (k.trans h))

theorem SameLeaf.trans (h : SameLeaf V K x y) (k : SameLeaf V K y z)
    (ha : AnalyticOnNhd ℝ V univ) : SameLeaf V K x z :=
  h.trans_on k (ha.mono (subset_univ _))

/-- With no zeros of the chosen velocity component the endpoint inequality
determines the sign of elapsed time. -/
theorem forward_sign (h : Runs V K x y) (hV : Continuous V)
    (l : Plane →L[ℝ] ℝ) (hn : ∀ w ∈ K, l (V w) ≠ 0) :
    0 < l (V x) * (l y - l x) ∧ 0 < l (V y) * (l y - l x) := by
  obtain ⟨T, u, hT, rfl, rfl, hu⟩ := h
  let f := l ∘ u
  let g := l ∘ V ∘ u
  have hc : ContinuousOn u (Icc 0 T) := fun t ht => (hu t ht).1.continuousAt.continuousWithinAt
  have hf : ContinuousOn f (Icc 0 T) := l.continuous.comp_continuousOn hc
  have hg : ContinuousOn g (Icc 0 T) := (l.continuous.comp hV).comp_continuousOn hc
  have hd (t) (ht : t ∈ Ioo 0 T) : HasDerivAt f (g t) t :=
    l.hasFDerivAt.comp_hasDerivAt t (hu _ (Ioo_subset_Icc_self ht)).1
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope f g hT hf hd
  have hi : t ∈ Icc 0 T := Ioo_subset_Icc_self ht
  have hsign {s r} (hs : s ∈ Icc 0 T) (hr : r ∈ Icc 0 T) :
      ¬(g s ≤ 0 ∧ 0 ≤ g r) := by
    intro hh
    obtain ⟨v, hv, hz⟩ := isPreconnected_Icc.intermediate_value hs hr hg hh
    exact hn _ (hu _ hv).2 hz
  have hprod (s) (hs : s ∈ Icc 0 T) : 0 < g s * (f T - f 0) := by
    rw [sub_zero, eq_div_iff hT.ne'] at he
    rw [← he, ← mul_assoc]
    refine mul_pos ?_ hT
    rcases lt_or_gt_of_ne (show g t ≠ 0 from hn _ (hu _ hi).2) with hneg | hpos
    · exact mul_pos_of_neg_of_neg (lt_of_not_ge fun h' => hsign hi hs ⟨hneg.le, h'⟩) hneg
    exact mul_pos (lt_of_not_ge fun h' => hsign hs hi ⟨h', hpos.le⟩) hpos
  exact ⟨hprod _ (left_mem_Icc.mpr hT.le), hprod _ (right_mem_Icc.mpr hT.le)⟩

theorem runs_iff (hV : Continuous V) (l : Plane →L[ℝ] ℝ) (hn : ∀ w ∈ K, l (V w) ≠ 0) :
    Runs V K x y ↔ SameLeaf V K x y ∧ 0 < l (V x) * (l y - l x) := by
  refine ⟨fun h => ⟨.inr (.inl h), (forward_sign h hV l hn).1⟩, ?_⟩
  rintro ⟨rfl | h | h, hpos⟩
  · simp at hpos
  · exact h
  have hneg := (forward_sign h hV l hn).2
  rw [← neg_sub (l y) (l x), mul_neg, neg_pos] at hneg
  exact (hpos.not_gt hneg).elim

theorem same_in_box {Y : Type} [TopologicalSpace Y] {a b : Y}
    {u : Y → Plane} (B : Holonomy.Box V x)
    {S : Set Y} (hs : IsPreconnected S) {time : Y → ℝ} (hc : ContinuousOn time S)
    (hu : ∀ t ∈ S, u t ∈ K ∧ time t ∈ Ioo (-B.δ) (0 + B.δ) ∧ B.flow (0, time t) = u t)
    (ha : a ∈ S) (hb : b ∈ S) : SameLeaf V K (u a) (u b) := by
  have H {d e} (hd : d ∈ S) (he : e ∈ S) (h : time d ≤ time e) :
      SameLeaf V K (u d) (u e) := by
    rw [← (hu d hd).2.2, ← (hu e he).2.2]
    apply suffix (u := fun t => B.flow (0, t)) h
    intro t ht
    obtain ⟨s, hsm, rfl⟩ := hs.intermediate_value hd he hc ht
    obtain ⟨hk, hi, heq⟩ := hu s hsm
    exact ⟨(B.run.self_of_nhds.2 _ hi).2, heq.symm ▸ hk⟩
  rcases le_total (time a) (time b) with h | h
  · exact H ha hb h
  exact (H hb ha h).symm

variable {u : ℝ → Plane} {cuts : Finset ℝ}

private theorem same_near (ha : AnalyticOnNhd ℝ V K)
    (hc : ContinuousOn u (Icc a b)) (hk : ∀ t ∈ Icc a b, u t ∈ K ∧ V (u t) ≠ 0)
    (hd : ∀ t ∈ Ioo a b, t ∉ cuts → ∃ r : ℝ, HasDerivAt u (r • V (u t)) t)
    {c : ℝ} (hcm : c ∈ Icc a b) :
    ∀ᶠ t in 𝓝[Icc a b] c, SameLeaf V K (u c) (u t) := by
  classical
  obtain ⟨B⟩ := boxAt (ha _ (hk c hcm).1) (hk c hcm).2
  let time := fun t => (B.coord (u t)).2
  let f := fun t => B.ξ (u t)
  have hzero : time c = 0 := congrArg Prod.snd B.zero
  have htime : ContinuousWithinAt time (Icc a b) c :=
    B.analytic.continuousAt.snd.comp_continuousWithinAt (hc c hcm)
  have ht : time c ∈ Ioo (-B.δ) (0 + B.δ) := by rw [hzero]; simpa using B.pos
  have hcuts : ∀ᶠ t in 𝓝 c, t ∉ cuts.erase c :=
    (cuts.erase c).finite_toSet.isClosed.isOpen_compl.mem_nhds (by simp)
  let good := fun t => AnalyticAt ℝ B.coord (u t) ∧
    fderiv ℝ B.ξ (u t) (V (u t)) = 0 ∧ B.flow (B.coord (u t)) = u t ∧
    time t ∈ Ioo (-B.δ) (0 + B.δ) ∧ t ∉ cuts.erase c
  have hnear : ∀ᶠ t in 𝓝[Icc a b] c, good t := by
    filter_upwards [(hc c hcm).tendsto.eventually B.analytic.eventually_analyticAt,
      (hc c hcm).tendsto.eventually (box_field B), (hc c hcm).tendsto.eventually B.right,
      htime (isOpen_Ioo.mem_nhds ht), hcuts.filter_mono nhdsWithin_le_nhds] with t h₁ h₂ h₃ h₄ h₅
    exact ⟨h₁, h₂.2, h₃, h₄, h₅⟩
  obtain ⟨l, r, hlr, hgood⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (eventually_nhdsWithin_iff.mp hnear)
  have H {d e : ℝ} (hde : d ≤ e) (heq : c = d ∨ c = e)
      (hm : Icc d e ⊆ Icc a b) (hs : Icc d e ⊆ Ioo l r) : SameLeaf V K (u d) (u e) := by
    have hdm := left_mem_Icc.mpr hde
    have hem := right_mem_Icc.mpr hde
    have hval (t) (ht : t ∈ Icc d e) : good t := hgood (hs ht) (hm ht)
    have hcoord : ContinuousOn (B.coord ∘ u) (Icc d e) := fun t ht =>
      (hval t ht).1.continuousAt.comp_continuousWithinAt (hc.mono hm t ht)
    have hd' (t) (ht : t ∈ Ioo d e) : HasDerivAt f 0 t := by
      have h := hval t (Ioo_subset_Icc_self ht)
      have ht' : t ≠ c := by rcases heq with h' | h' <;> linarith [ht.1, ht.2]
      obtain ⟨s, hs'⟩ := hd t ⟨(hm hdm).1.trans_lt ht.1, ht.2.trans_le (hm hem).2⟩
        (fun h' => h.2.2.2.2 (Finset.mem_erase.mpr ⟨ht', h'⟩))
      have hf : AnalyticAt ℝ B.ξ (u t) := analyticAt_fst.comp h.1
      have hz := hf.differentiableAt.hasFDerivAt.comp_hasDerivAt t hs'
      rw [map_smul, h.2.1, smul_zero] at hz
      exact hz
    have hconst (t) (ht : t ∈ Icc d e) : f t = f d := by
      rcases ht.1.eq_or_lt with rfl | hlt
      · rfl
      obtain ⟨s, _, hh⟩ := exists_hasDerivAt_eq_slope f (fun _ => 0) hlt
        (hcoord.fst.mono (Icc_subset_Icc_right ht.2))
        (fun s h => hd' s ⟨h.1, h.2.trans_le ht.2⟩)
      have := (eq_div_iff (sub_pos.mpr hlt).ne').mp hh
      linarith
    have hcm' : c ∈ Icc d e := heq.elim (fun h => h.symm ▸ hdm) (fun h => h.symm ▸ hem)
    apply same_in_box B isPreconnected_Icc hcoord.snd _ hdm hem
    intro t ht
    have hf : B.ξ (u t) = 0 := (hconst t ht).trans ((hconst c hcm').symm.trans B.ξ₀)
    have hp : (0, time t) = B.coord (u t) := Prod.ext hf.symm rfl
    exact ⟨(hk _ (hm ht)).1, (hval t ht).2.2.2.1,
      (congrArg B.flow hp).trans (hval t ht).2.2.1⟩
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds hlr)] with t hm ht
  rcases le_total c t with h | h
  · exact H h (.inl rfl) (ordConnected_Icc.out hcm hm) (ordConnected_Ioo.out hlr ht)
  exact (H h (.inr rfl) (ordConnected_Icc.out hm hcm) (ordConnected_Ioo.out ht hlr)).symm

/-- A continuous path which is tangent off finitely many parameter values
joins points reachable from one another in the given set. No nonzero speed
assumption is imposed on the path. -/
theorem sameLeaf_of_tangent_on (ha : AnalyticOnNhd ℝ V K) (hab : a ≤ b)
    (hc : ContinuousOn u (Icc a b)) (hk : ∀ t ∈ Icc a b, u t ∈ K ∧ V (u t) ≠ 0)
    (hd : ∀ t ∈ Ioo a b, t ∉ cuts → ∃ r : ℝ, HasDerivAt u (r • V (u t)) t) :
    SameLeaf V K (u a) (u b) := by
  have : PreconnectedSpace (Icc a b) := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  let f : Icc a b → Prop := fun t => SameLeaf V K (u a) (u t)
  have h : IsLocallyConstant f := by
    apply (IsLocallyConstant.iff_eventually_eq f).mpr
    intro t
    have he : Tendsto (fun s : Icc a b => (s : ℝ)) (𝓝 t) (𝓝[Icc a b] t.val) :=
      tendsto_nhdsWithin_iff.mpr ⟨continuous_subtype_val.continuousAt, .of_forall Subtype.property⟩
    filter_upwards [he.eventually (same_near ha hc hk hd t.property)] with s hs
    exact propext ⟨fun k => SameLeaf.trans_on k hs.symm ha, fun k => SameLeaf.trans_on k hs ha⟩
  exact (h.apply_eq_of_preconnectedSpace ⟨a, left_mem_Icc.mpr hab⟩
    ⟨b, right_mem_Icc.mpr hab⟩).mp (.inl rfl)

theorem sameLeaf_of_tangent (ha : AnalyticOnNhd ℝ V univ) (hab : a ≤ b)
    (hc : ContinuousOn u (Icc a b)) (hk : ∀ t ∈ Icc a b, u t ∈ K ∧ V (u t) ≠ 0)
    (hd : ∀ t ∈ Ioo a b, t ∉ cuts → ∃ r : ℝ, HasDerivAt u (r • V (u t)) t) :
    SameLeaf V K (u a) (u b) :=
  sameLeaf_of_tangent_on (ha.mono (subset_univ _)) hab hc hk hd

end DulacOmin.Tangency
