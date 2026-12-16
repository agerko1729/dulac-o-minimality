module

public import DulacOmin.Cone

@[expose] public section

/-!
# Meetings of monotone trajectories with boundary arcs

We prove the crossing and coincidence steps of the cut lemma in
*A common o-minimal structure for Dulac maps and first returns*.
The proof works in time coordinates. At a meeting the sign of the
time derivative of the vertical difference is the opposite of the
oriented determinant. Uniqueness in flow time uses the Dulac project's
`GermFlow.Solution.unique`.
-/

noncomputable section

open Set Filter Function Dulac Dulac.Surface
open scoped Topology

namespace DulacOmin.Cuts

variable {V : Plane → Plane} {u : ℝ → Plane} {a b : ℝ} {Z D : Set Plane}

def RegularArc (V : Plane → Plane) (u : ℝ → Plane) (a b : ℝ) : Prop :=
  ∀ t ∈ Icc a b, HasDerivAt u (V (u t)) t ∧ (V (u t)).1 ≠ 0

def times (u : ℝ → Plane) (a b : ℝ) (D : Set Plane) := Icc a b ∩ u ⁻¹' D

/-- An edge is met once at most, or its time preimage is an interval and
all its points lie in the tangent tests. -/
def Edge (V : Plane → Plane) (Z D : Set Plane) : Prop :=
  ∀ {u a b}, RegularArc V u a b →
    (times u a b D).Subsingleton ∨ ((times u a b D).OrdConnected ∧ D ⊆ Z)

theorem Edge.mono {Z' : Set Plane} (h : Edge V Z D) (hk : Z ⊆ Z') : Edge V Z' D :=
  fun hu => (h hu).imp_right fun hh => ⟨hh.1, hh.2.trans hk⟩

theorem Edge.empty : Edge V Z ∅ := fun _ => .inl fun _ hx _ _ => hx.2.elim

theorem Edge.rest (h : ∀ w ∈ D, V w = 0) : Edge V Z D := by
  intro u a b hu
  exact .inl fun t ht _ _ => ((hu t ht.1).2 (congrArg Prod.fst (h _ ht.2))).elim

variable (hV : AnalyticOnNhd ℝ V univ)

local notation "X₀" => ContinuousLinearMap.fst ℝ ℝ ℝ

theorem RegularArc.sign (hu : RegularArc V u a b) (hV : AnalyticOnNhd ℝ V univ)
    {c d} (hc : c ∈ Icc a b) (hd : d ∈ Icc a b) (hcd : c < d) :
    0 < (V (u c)).1 * ((u d).1 - (u c).1) ∧ 0 < (V (u d)).1 * ((u d).1 - (u c).1) := by
  have hr : Runs V {w | (V w).1 ≠ 0} (u c) (u d) :=
    Cone.subarc hcd fun t ht => hu _ (Icc_subset_Icc hc.1 hd.2 ht)
  exact Tangency.forward_sign hr (continuousOn_univ.mp hV.continuousOn) X₀ (fun _ h => h)

theorem RegularArc.x_inj (hu : RegularArc V u a b) (hV : AnalyticOnNhd ℝ V univ) :
    InjOn (fun t => (u t).1) (Icc a b) := by
  intro c hc d hd he
  change (u c).1 = (u d).1 at he
  rcases lt_trichotomy c d with h | h | h
  · have := (hu.sign hV hc hd h).1
    simp [he] at this
  · exact h
  have := (hu.sign hV hd hc h).1
  simp [he] at this

theorem RegularArc.in_interval (hu : RegularArc V u a b) (hV : AnalyticOnNhd ℝ V univ)
    {I : Set ℝ} (hI : I.OrdConnected) {c d} (hc : c ∈ Icc a b) (hd : d ∈ Icc a b)
    (h₁ : (u c).1 ∈ I) (h₂ : (u d).1 ∈ I) {t} (ht : t ∈ Icc c d) : (u t).1 ∈ I := by
  rcases ht.1.eq_or_lt with rfl | hl
  · exact h₁
  rcases ht.2.eq_or_lt with rfl | hr
  · exact h₂
  have hm : t ∈ Icc a b := Icc_subset_Icc hc.1 hd.2 ht
  have hp := (hu.sign hV hc hm hl).2
  have hq := (hu.sign hV hm hd hr).1
  rcases mul_pos_iff.mp hp with hp | hp <;> rcases mul_pos_iff.mp hq with hq | hq
  · exact hI.out h₁ h₂ ⟨(sub_pos.mp hp.2).le, (sub_pos.mp hq.2).le⟩
  · exact (hp.1.not_gt hq.1).elim
  · exact (hq.1.not_gt hp.1).elim
  exact hI.out h₂ h₁ ⟨(sub_neg.mp hq.2).le, (sub_neg.mp hp.2).le⟩

include hV in
theorem Edge.vertical (h : ∀ p ∈ D, ∀ q ∈ D, p.1 = q.1) : Edge V Z D :=
  fun hu => .inl fun _ hp _ hq => hu.x_inj hV hp.1 hq.1 (h _ hp.2 _ hq.2)

/-- On a monotone arc, a second regular passage between the same endpoints
contains the entire intervening arc. -/
theorem RegularArc.same_image (hu : RegularArc V u a b) (hV : AnalyticOnNhd ℝ V univ)
    (hab : a < b) (hr : Runs V D (u a) (u b)) :
    MapsTo u (Icc a b) D := by
  obtain ⟨L, v, hL, hx, hy, hv⟩ := hr
  let F := fun w : ℝ × Plane => V w.2
  have H (t) (ht : t ∈ Icc 0 (min (b - a) L)) : GermFlow.Solution F 0 (fun s => u (s+a)) t :=
    ⟨(hu _ ⟨by linarith [ht.1], by linarith [ht.2.trans (min_le_left ..)]⟩).1.comp_add_const t a,
      (hV _ (mem_univ _)).comp_of_eq analyticAt_snd rfl⟩
  have G (t) (ht : t ∈ Icc 0 (min (b - a) L)) : GermFlow.Solution F 0 v t :=
    ⟨(hv _ ⟨ht.1, ht.2.trans (min_le_right ..)⟩).1,
      (hV _ (mem_univ _)).comp_of_eq analyticAt_snd rfl⟩
  have he := GermFlow.Solution.unique H G (by simpa using hx.symm)
  have hlen : b - a ≤ L := by
    by_contra! h
    have he' := he (show L ∈ Icc 0 (min (b - a) L) from ⟨hL.le, le_min h.le le_rfl⟩)
    have hl : L + a ∈ Icc a b := ⟨by linarith, by linarith⟩
    have := hu.x_inj hV hl (right_mem_Icc.mpr hab.le) (congrArg Prod.fst (he'.trans hy))
    linarith
  intro t ht
  have ht' : t - a ∈ Icc 0 L := ⟨sub_nonneg.mpr ht.1, (sub_le_sub_right ht.2 a).trans hlen⟩
  have h := he (show t - a ∈ Icc 0 (min (b - a) L) from
    ⟨ht'.1, le_min (sub_le_sub_right ht.2 a) ht'.2⟩)
  have he' : u t = v (t - a) := by simpa using h
  exact he'.symm ▸ (hv _ ht').2

include hV in
theorem Edge.tangent (hZ : D ⊆ Z) (hn : ∀ w ∈ D, (V w).1 ≠ 0)
    (h : ∀ x ∈ D, ∀ y ∈ D, Tangency.SameLeaf V D x y) : Edge V Z D := by
  intro u a b hu
  refine .inr ⟨⟨fun c hc d hd t ht => ?_⟩, hZ⟩
  rcases (ht.1.trans ht.2).eq_or_lt with he | hlt
  · have : t = c := by linarith [ht.1, ht.2]
    exact this.symm ▸ hc
  have hs := Icc_subset_Icc hc.1.1 hd.1.2
  have hr := (Tangency.runs_iff (continuousOn_univ.mp hV.continuousOn) X₀ hn).mpr
    ⟨h _ hc.2 _ hd.2, (hu.sign hV hc.1 hd.1 hlt).1⟩
  exact ⟨hs ht, RegularArc.same_image (fun _ hm => hu _ (hs hm)) hV hlt hr ht⟩

theorem parallel_of_det {v w : Plane} (hv : v ≠ 0) (hd : det v w = 0) :
    ∃ r : ℝ, r • v = w := by
  let n := v.1 • ContinuousLinearMap.snd ℝ ℝ ℝ - v.2 • X₀
  have h (p : Plane) : n p = det v p := rfl
  have hn : n ≠ 0 := by
    intro he
    have hh := Hilbert16.Rotation.det_J_pos hv
    rw [← h, he] at hh
    simp at hh
  exact Tangency.parallel_of_kernel hn hv (by rw [h, det]; ring) hd

variable {I : Set ℝ} {g : ℝ → Plane}

theorem graph_deriv (ho : IsOpen I) (hg : AnalyticOnNhd ℝ g I)
    (hx : ∀ x ∈ I, (g x).1 = x) {x} (h : x ∈ I) : (deriv g x).1 = 1 := by
  have hd := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt x
    (hg _ h).differentiableAt.hasDerivAt
  have he : (fun x => (g x).1) =ᶠ[𝓝 x] id := (ho.eventually_mem h).mono hx
  exact hd.unique ((hasDerivAt_id x).congr_of_eventuallyEq he)

include hV in
theorem Edge.tangent_graph (ho : IsOpen I) (hi : I.OrdConnected) (hg : AnalyticOnNhd ℝ g I)
    (hx : ∀ x ∈ I, (g x).1 = x) (hZ : g '' I ⊆ Z)
    (ht : ∀ x ∈ I, V (g x) ≠ 0 ∧ det (V (g x)) (deriv g x) = 0) :
    Edge V Z (g '' I) := by
  have hd (x) (h : x ∈ I) : ∃ r : ℝ, r • V (g x) = deriv g x :=
    parallel_of_det (ht x h).1 (ht x h).2
  apply Edge.tangent hV hZ
  · rintro _ ⟨x, h, rfl⟩ he
    obtain ⟨r, hr⟩ := hd _ h
    have := graph_deriv ho hg hx h
    rw [← hr] at this
    simp [he] at this
  have H {x y} (hx' : x ∈ I) (hy : y ∈ I) (hxy : x ≤ y) :
      Tangency.SameLeaf V (g '' I) (g x) (g y) := by
    have hs := hi.out hx' hy
    apply Tangency.sameLeaf_of_tangent (cuts := ∅) hV hxy (hg.continuousOn.mono hs)
      (fun t h => ⟨mem_image_of_mem _ (hs h), (ht _ (hs h)).1⟩)
    intro t h _
    obtain ⟨r, hr⟩ := hd _ (hs (Ioo_subset_Icc_self h))
    exact ⟨r, hr.symm ▸ (hg _ (hs (Ioo_subset_Icc_self h))).differentiableAt.hasDerivAt⟩
  rintro _ ⟨x, hx', rfl⟩ _ ⟨y, hy, rfl⟩
  exact (le_total x y).elim (H hx' hy) (fun h => (H hy hx' h).symm)

include hV in
theorem Edge.transverse_graph (ho : IsOpen I) (hi : I.OrdConnected) (hg : AnalyticOnNhd ℝ g I)
    (hx : ∀ x ∈ I, (g x).1 = x)
    (ht : ∀ x ∈ I, det (V (g x)) (deriv g x) ≠ 0) : Edge V Z (g '' I) := by
  intro u a b hu
  let q := fun x => det (V (g x)) (deriv g x)
  have hq : ContinuousOn q I := by
    have hv := (continuousOn_univ.mp hV.continuousOn).comp_continuousOn hg.continuousOn
    have hd : ContinuousOn (deriv g) I := fun x hx' => (hg x hx').deriv.continuousAt.continuousWithinAt
    exact (hv.fst.mul hd.snd).sub (hv.snd.mul hd.fst)
  have hne {s r} (hs : s ∈ I) (hr : r ∈ I) : ¬(q s ≤ 0 ∧ 0 ≤ q r) := by
    intro hh
    obtain ⟨v, hv, hz⟩ := hi.isPreconnected.intermediate_value hs hr hq hh
    exact ht _ hv hz
  have hpos {s r} (hs : s ∈ I) (hr : r ∈ I) : 0 < q s * q r := by
    rcases lt_or_gt_of_ne (show q s ≠ 0 from ht _ hs) with hn | hp
    · exact mul_pos_of_neg_of_neg hn (lt_of_not_ge fun h => hne hs hr ⟨hn.le, h⟩)
    exact mul_pos hp (lt_of_not_ge fun h => hne hr hs ⟨h, hp.le⟩)
  let J := times u a b (g '' I)
  have meet {s} (hs : s ∈ J) : (u s).1 ∈ I ∧ g (u s).1 = u s := by
    obtain ⟨x, hh, he⟩ := hs.2
    rw [← he, hx x hh]
    exact ⟨hh, rfl⟩
  have H {c d} (hc : c ∈ J) (hd : d ∈ J) (hcd : c < d) : False := by
    let k := q (u c).1
    have hk : k ≠ 0 := ht _ (meet hc).1
    let f := fun t => k * ((g (u t).1).2 - (u t).2)
    have hx' (t) (h : t ∈ Icc c d) : (u t).1 ∈ I :=
      hu.in_interval hV hi hc.1 hd.1 (meet hc).1 (meet hd).1 h
    have hf (t) (h : t ∈ Icc c d) : HasDerivAt f
        (k * ((V (u t)).1 * (deriv g (u t).1).2 - (V (u t)).2)) t := by
      have hd' := (hu t (Icc_subset_Icc hc.1.1 hd.1.2 h)).1
      have ha := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hd'
      have hb := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hd'
      have he := ((hg _ (hx' t h)).differentiableAt.hasDerivAt).scomp t ha
      have hh := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t he
      exact (hh.sub hb).const_mul k
    have hz {s} (h : s ∈ J) : f s = 0 := by simp [f, (meet h).2]
    have hh : 0 < f d := by
      apply Cone.positive_after hcd (fun t h => (hf t h).continuousAt.continuousWithinAt) _ (hz hc).ge
      intro t h he
      have he' : g (u t).1 = u t := Prod.ext (hx _ (hx' t h))
        (sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hk))
      refine ⟨_, ?_, hf t h⟩
      have hpos' : 0 < k * q (u t).1 := hpos (meet hc).1 (hx' t h)
      simpa only [q, det, he', graph_deriv ho hg hx (hx' t h), mul_one] using hpos'
    exact hh.ne' (hz hd)
  exact .inl fun _ hc _ hd => le_antisymm (le_of_not_gt (H hd hc)) (le_of_not_gt (H hc hd))

end DulacOmin.Cuts
