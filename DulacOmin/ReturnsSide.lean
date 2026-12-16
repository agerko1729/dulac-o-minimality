module

public import Hilbert16.Geometry

@[expose] public section

/-!
# A transverse piece crosses a Jordan trajectory arc at most once

Here only part of the Jordan curve is a solution. The normal offset
has a locally constant side along the open trajectory arc. This
works even when the other part of the curve is merely a closed
connector.

The coordinate transport, derivative of the normal map, strip
argument and inverse-coordinate calculation adapt Alex Gerko's
[`Jordan`](https://github.com/agerko1729/hilbert-16-uniform/blob/b415e7ba0ec3fc30b65fb2a4bc1564c7a0f9f2b2/Dulac/Geometry/Jordan.lean),
[`Collar`](https://github.com/agerko1729/hilbert-16-uniform/blob/b415e7ba0ec3fc30b65fb2a4bc1564c7a0f9f2b2/Dulac/Dynamics/Collar.lean)
and [`Crossing`](https://github.com/agerko1729/hilbert-16-uniform/blob/b415e7ba0ec3fc30b65fb2a4bc1564c7a0f9f2b2/Dulac/Dynamics/Crossing.lean).
The common boundary theorem is `JordanCurve.component_boundary_eq`
from [JordanPick](https://github.com/rkirov/jordan_pick), using
Maehara's argument and the Brouwer fixed-point theorem.
-/

noncomputable section
open Set Filter Function Topology Dulac Dulac.Collar Dulac.Geometry
namespace DulacOmin.Returns

variable {X : Plane → Plane} {γ : ℝ → Plane} {s A B F H : Set Plane} {a b t : ℝ}

theorem jordan_closure (hJ : Jordan s) : s ⊆ closure (inside s) ∧ s ⊆ closure (outside s) := by
  obtain ⟨x, hx, y, hy, hx', hy'⟩ := hJ.components
  have hne : connectedComponentIn sᶜ x ≠ connectedComponentIn sᶜ y :=
    fun h => hy.2 (h ▸ hx.2)
  obtain ⟨e⟩ := hJ
  let f := toEuclid.toHomeomorph
  let g := JordanCurve.Arcs.circleHomeoSphere.symm.trans e
  let r := f ∘ Subtype.val ∘ g
  have hc : Continuous r := f.continuous.comp (continuous_subtype_val.comp g.continuous)
  have hi : Injective r := f.injective.comp (Subtype.val_injective.comp g.injective)
  have hs : range r = f '' s := by
    rw [show r = f ∘ Subtype.val ∘ g from rfl, range_comp, g.surjective.range_comp]
    simp
  have hf : f '' sᶜ = (range r)ᶜ := by rw [hs, f.image_compl]
  have hm {z : Plane} (hz : z ∈ sᶜ) : f z ∈ (range r)ᶜ := hf ▸ mem_image_of_mem _ hz
  have he {z : Plane} (hz : z ∈ sᶜ) :
      f '' connectedComponentIn sᶜ z = connectedComponentIn (range r)ᶜ (f z) := by
    rw [f.image_connectedComponentIn hz, hf]
  have h {u v : Plane} (hu : u ∈ sᶜ) (hv : v ∈ sᶜ)
      (hd : connectedComponentIn sᶜ v ≠ connectedComponentIn sᶜ u) :
      s ⊆ closure (connectedComponentIn sᶜ u) := by
    have hd' : connectedComponentIn (range r)ᶜ (f v) ≠ connectedComponentIn (range r)ᶜ (f u) := by
      rw [← he hu, ← he hv]
      exact fun h => hd (f.injective.image_injective h)
    have hb := JordanCurve.component_boundary_eq JordanCurve.Brouwer.brouwerFPT hc hi
      (hm hu) ⟨f v, hm hv, hd'⟩
    intro z hz
    have hz' : f z ∈ frontier (connectedComponentIn (range r)ᶜ (f u)) := by
      rw [hb, hs]
      exact mem_image_of_mem _ hz
    have hw := frontier_subset_closure hz'
    rw [← he hu, ← f.image_closure] at hw
    obtain ⟨w, hw, hw'⟩ := hw
    exact f.injective hw' ▸ hw
  rw [hx', hy']
  exact ⟨h hx.1 hy.1 hne.symm, h hy.1 hx.1 hne⟩

private theorem normal_derivative (hX : ContDiff ℝ 1 X)
    (hd : ∀ᶠ r in 𝓝 t, HasDerivAt γ (X (γ r)) r) (hv : X (γ t) ≠ 0) :
    HasStrictFDerivAt (normal X γ) (frame (X (γ t)) hv : Plane →L[ℝ] Plane) (t, 0) := by
  have hs : HasStrictDerivAt γ (X (γ t)) t := hasStrictDerivAt_of_hasDerivAt_of_continuousAt
    hd (hX.continuous.continuousAt.comp hd.self_of_nhds.continuousAt)
  have h₁ := hs.hasStrictFDerivAt.comp (t, (0 : ℝ)) (ContinuousLinearMap.fst ℝ ℝ ℝ).hasStrictFDerivAt
  have h₂ := (rotate.hasStrictFDerivAt.comp (γ t) (hX.hasStrictFDerivAt one_ne_zero)).comp
    (t, (0 : ℝ)) h₁
  have h₃ := h₁.add ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasStrictFDerivAt.smul h₂)
  refine h₃.congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro p
  change _ = p.1 • X (γ t) + p.2 • rotate (X (γ t))
  simp

private theorem near_arc (ht : t ∈ Ioo a b) (hc : ContinuousOn γ (Icc a b))
    (hi : InjOn γ (Icc a b)) (hF : IsClosed F) (hdis : Disjoint (γ '' Ioo a b) F)
    {U : Set ℝ} (hU : U ∈ 𝓝 t) :
    ∀ᶠ x in 𝓝 (γ t), x ∈ γ '' Icc a b ∪ F → x ∈ γ '' U := by
  obtain ⟨V, hV, ho, hm⟩ := mem_nhds_iff.mp hU
  let K := Icc a b ∩ Vᶜ
  have hk : IsCompact K := isCompact_Icc.inter_right ho.isClosed_compl
  have hclosed : IsClosed (γ '' K ∪ F) :=
    (hk.image_of_continuousOn (hc.mono inter_subset_left)).isClosed.union hF
  have hn : γ t ∉ γ '' K ∪ F := by
    rintro (⟨u, hu, he⟩ | h)
    · exact hu.2 ((hi hu.1 (Ioo_subset_Icc_self ht) he).symm ▸ hm)
    exact disjoint_left.mp hdis ⟨t, ht, rfl⟩ h
  filter_upwards [hclosed.isOpen_compl.mem_nhds hn] with x hx
  rintro (⟨u, hu, rfl⟩ | h)
  · have hu' : u ∈ V := by
      by_contra he
      exact hx (.inl ⟨u, ⟨hu, he⟩, rfl⟩)
    exact ⟨u, hV hu', rfl⟩
  exact (hx (.inr h)).elim

private theorem local_strip (ht : t ∈ Ioo a b) (hc : ContinuousOn γ (Icc a b))
    (hi : InjOn γ (Icc a b)) (hF : IsClosed F) (hdis : Disjoint (γ '' Ioo a b) F)
    {hv : X (γ t) ≠ 0}
    (hd : HasStrictFDerivAt (normal X γ) (frame (X (γ t)) hv : Plane →L[ℝ] Plane) (t, 0)) :
    ∀ᶠ p in 𝓝 (t, (0 : ℝ)), normal X γ p ∈ γ '' Icc a b ∪ F → p.2 = 0 := by
  let e := hd.toOpenPartialHomeomorph (normal X γ)
  have hs : e.source ∈ 𝓝 (t, (0 : ℝ)) :=
    e.open_source.mem_nhds hd.mem_toOpenPartialHomeomorph_source
  have he' : ∀ᶠ r in 𝓝 t, (r, (0 : ℝ)) ∈ e.source :=
    (continuous_id.prodMk continuous_const).continuousAt hs
  have he := near_arc ht hc hi hF hdis he'
  have hf : Tendsto (normal X γ) (𝓝 (t, 0)) (𝓝 (γ t)) := by simpa using hd.continuousAt.tendsto
  filter_upwards [hs, hf.eventually he] with p hp h hmem
  obtain ⟨r, hr, heq⟩ := h hmem
  have h' : e (r, 0) = e p := (normal_zero r).trans heq
  exact congrArg Prod.snd (e.injOn hp hr h'.symm)

private def stripOn (X : Plane → Plane) (γ : ℝ → Plane) (I J : Set ℝ) :=
  normal X γ '' (I ×ˢ J)

private def Aligned (X : Plane → Plane) (γ : ℝ → Plane) (A B : Set Plane) : Set ℝ :=
  {t | ∃ I ∈ 𝓝 t, ∃ ε : ℝ, 0 < ε ∧
    stripOn X γ I (Ioo 0 ε) ⊆ A ∧ stripOn X γ I (Ioo (-ε) 0) ⊆ B}

private theorem open_aligned : IsOpen (Aligned X γ A B) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro t ⟨I, hI, h⟩
  exact (eventually_eventually_nhds.mpr hI).mono fun _ ht => ⟨I, ht, h⟩

private theorem disjoint_aligned (hdis : Disjoint A B) :
    Disjoint (Aligned X γ A B) (Aligned X γ B A) := by
  apply disjoint_left.mpr
  rintro t ⟨I, hI, ε, hε, hp, _⟩ ⟨J, hJ, δ, hδ, hq, _⟩
  obtain ⟨u, hu, hu'⟩ := exists_between (lt_min hε hδ)
  exact disjoint_left.mp hdis
    (hp ⟨(t, u), ⟨mem_of_mem_nhds hI, hu, hu'.trans_le (min_le_left _ _)⟩, rfl⟩)
    (hq ⟨(t, u), ⟨mem_of_mem_nhds hJ, hu, hu'.trans_le (min_le_right _ _)⟩, rfl⟩)

private theorem local_alignment (ht : t ∈ Ioo a b)
    (hX : ContDiff ℝ 1 X) (hγ : ∀ r ∈ Icc a b, HasDerivAt γ (X (γ r)) r) (hv : X (γ t) ≠ 0)
    (hi : InjOn γ (Icc a b)) (hF : IsClosed F) (hdis : Disjoint (γ '' Ioo a b) F)
    (hsep : SeparatedSides (γ '' Icc a b ∪ F) A B) (hA : γ t ∈ closure A) (hB : γ t ∈ closure B) :
    t ∈ Aligned X γ A B ∪ Aligned X γ B A := by
  have hcont : ContinuousOn γ (Icc a b) := fun r hr => (hγ r hr).continuousAt.continuousWithinAt
  have hn := normal_derivative hX ((isOpen_Ioo.eventually_mem ht).mono
    fun r hr => hγ r (Ioo_subset_Icc_self hr)) hv
  have hw := local_strip ht hcont hi hF hdis hn
  rw [nhds_prod_eq] at hw
  obtain ⟨U, hU, V, hV, hw⟩ := Filter.mem_prod_iff.mp hw
  obtain ⟨l, r, ht', hi⟩ :=
    mem_nhds_iff_exists_Ioo_subset.mp (inter_mem hU (isOpen_Ioo.mem_nhds ht))
  let I := Ioo l r
  have hI : I ∈ 𝓝 t := isOpen_Ioo.mem_nhds ht'
  obtain ⟨ε, hε, he⟩ := Metric.mem_nhds_iff.mp hV
  have hchoose (J : Set ℝ) (hj : IsPreconnected J) (hz : ∀ y ∈ J, y ≠ 0 ∧ |y| < ε) :
      stripOn X γ I J ⊆ A ∨ stripOn X γ I J ⊆ B := by
    have hc : ContinuousOn (normal X γ) (I ×ˢ J) := by
      intro w hh
      have hg := (hγ w.1 (Ioo_subset_Icc_self (hi hh.1).2)).continuousAt.comp
        (continuousAt_fst (p := w))
      exact (hg.add (continuousAt_snd.smul (rotate.continuous.continuousAt.comp
        (hX.continuous.continuousAt.comp hg)))).continuousWithinAt
    apply ((isPreconnected_Ioo.prod hj).image _ hc).subset_or_subset
      hsep.open_left hsep.open_right hsep.disj
    rw [hsep.cover]
    rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩ hmem
    have hy' : y ∈ V := he (by simpa using (hz y hy).2)
    exact (hz y hy).1 (hw (show (x, y) ∈ U ×ˢ V from ⟨(hi hx).1, hy'⟩) hmem)
  have hN : stripOn X γ I (Ioo (-ε) ε) ∈ 𝓝 (γ t) := by
    have h := hn.map_nhds_eq_of_equiv
    rw [normal_zero] at h
    rw [← h, mem_map, nhds_prod_eq]
    exact mem_of_superset (prod_mem_prod hI (Ioo_mem_nhds (neg_neg_of_pos hε) hε))
      (subset_preimage_image _ _)
  have hboth (A B : Set Plane) (h : SeparatedSides (γ '' Icc a b ∪ F) A B)
      (hc : γ t ∈ closure B) (hl : stripOn X γ I (Ioo 0 ε) ⊆ A)
      (hr : stripOn X γ I (Ioo (-ε) 0) ⊆ A) : False := by
    obtain ⟨W, hW, ho, hm⟩ := mem_nhds_iff.mp hN
    obtain ⟨y, hy, hy'⟩ := mem_closure_iff.mp hc W ho hm
    obtain ⟨⟨u, v⟩, ⟨hu, hv, hv'⟩, he⟩ := hW hy
    rcases lt_trichotomy v 0 with hn | hz | hp
    · exact disjoint_left.mp h.disj (hr ⟨(u, v), ⟨hu, hv, hn⟩, he⟩) hy'
    · subst v
      rw [normal_zero] at he
      exact h.symm.excludes hy' (.inl ⟨u, Ioo_subset_Icc_self (hi hu).2, he⟩)
    exact disjoint_left.mp h.disj (hl ⟨(u, v), ⟨hu, hp, hv'⟩, he⟩) hy'
  have hp := hchoose (Ioo 0 ε) isPreconnected_Ioo
    (fun y hy => ⟨hy.1.ne', by rw [abs_of_pos hy.1]; exact hy.2⟩)
  have hm := hchoose (Ioo (-ε) 0) isPreconnected_Ioo
    (fun y hy => ⟨hy.2.ne, abs_lt.mpr ⟨hy.1, hy.2.trans hε⟩⟩)
  rcases hp with hp | hp <;> rcases hm with hm | hm
  · exact (hboth _ _ hsep hB hp hm).elim
  · exact .inl ⟨I, hI, ε, hε, hp, hm⟩
  · exact .inr ⟨I, hI, ε, hε, hp, hm⟩
  exact (hboth _ _ hsep.symm hA hp hm).elim

private theorem sqnorm_pos {v : Plane} (hv : v ≠ 0) : 0 < v.1 ^ 2 + v.2 ^ 2 := by
  by_cases hx : v.1 = 0
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _)
      (sq_pos_of_ne_zero (fun hy => hv (Prod.ext hx hy)))
  exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hx) (sq_nonneg _)

/-- The sign of the normal coordinate agrees with the oriented
crossing sign and the inverse time stays in the chosen patch. -/
private theorem aligned_crossing (hX : ContDiff ℝ 1 X)
    (hγ : ∀ᶠ r in 𝓝 t, HasDerivAt γ (X (γ r)) r) (hv : X (γ t) ≠ 0)
    (hm : t ∈ Aligned X γ A B) {σ : ℝ → Plane} {v : Plane} {c : ℝ}
    (hσ : HasDerivAt σ v c) (heq : σ c = γ t) :
    (0 < det (X (σ c)) v → ∀ᶠ z in 𝓝 c, (c < z → σ z ∈ A) ∧ (z < c → σ z ∈ B)) ∧
    (det (X (σ c)) v < 0 → ∀ᶠ z in 𝓝 c, (c < z → σ z ∈ B) ∧ (z < c → σ z ∈ A)) := by
  obtain ⟨I, hI, ε, hε, hp, hm⟩ := hm
  have hd := normal_derivative hX hγ hv
  let g := hd.localInverse (normal X γ) (frame (X (γ t)) hv) (t, 0)
  let f := fun z => (g (σ z)).2
  have he : normal X γ (t, 0) = σ c := (normal_zero t).trans heq.symm
  have hbase : g (σ c) = (t, 0) := by unfold g; rw [← he, hd.localInverse_apply_image]
  have h₀ : f c = 0 := congrArg Prod.snd hbase
  have hi := hd.to_localInverse.hasFDerivAt
  rw [he] at hi
  have hf : HasDerivAt f (det (X (γ t)) v / ((X (γ t)).1 ^ 2 + (X (γ t)).2 ^ 2)) c :=
    hi.snd.comp_hasDerivAt c hσ
  have he' : ∀ᶠ z in 𝓝 c, normal X γ (g (σ z)) = σ z := by
    have hr := hd.eventually_right_inverse
    rw [he] at hr
    exact hσ.continuousAt.eventually hr
  have hn : ∀ᶠ z in 𝓝 c, g (σ z) ∈ I ×ˢ Ioo (-ε) ε := by
    have ht : Tendsto (g ∘ σ) (𝓝 c) (𝓝 (t, 0)) := hbase ▸ (hi.continuousAt.comp hσ.continuousAt)
    exact ht (prod_mem_nhds hI (Ioo_mem_nhds (neg_neg_of_pos hε) hε))
  rw [heq]
  constructor
  · intro h
    have hs := hf.tendsto_slope.eventually_const_lt (div_pos h (sqnorm_pos hv))
    filter_upwards [he', hn, eventually_nhdsWithin_iff.mp hs] with z he hn hs
    constructor
    · intro hz
      have hh := (slope_pos_iff_of_le hz.le).mp (hs hz.ne')
      rw [h₀] at hh
      exact hp ⟨g (σ z), ⟨hn.1, hh, hn.2.2⟩, he⟩
    · intro hz
      have hh := (slope_pos_iff_of_le hz.le).mp (slope_comm f c z ▸ hs hz.ne)
      rw [h₀] at hh
      exact hm ⟨g (σ z), ⟨hn.1, hn.2.1, hh⟩, he⟩
  intro h
  have hs := hf.tendsto_slope.eventually_lt_const (div_neg_of_neg_of_pos h (sqnorm_pos hv))
  filter_upwards [he', hn, eventually_nhdsWithin_iff.mp hs] with z he hn hs
  constructor
  · intro hz
    have hh := (slope_neg_iff_of_le hz.le).mp (hs hz.ne')
    rw [h₀] at hh
    exact hm ⟨g (σ z), ⟨hn.1, hn.2.1, hh⟩, he⟩
  intro hz
  have hh := (slope_neg_iff_of_le hz.le).mp (slope_comm f c z ▸ hs hz.ne)
  rw [h₀] at hh
  exact hp ⟨g (σ z), ⟨hn.1, hh, hn.2.2⟩, he⟩

/-- A transverse piece disjoint from the closing connector meets
the open solution arc in at most one point. -/
theorem partial_crossing (hX : ContDiff ℝ 1 X) {γ : ℝ → Plane} {a b : ℝ}
    (hd : ∀ t ∈ Icc a b, HasDerivAt γ (X (γ t)) t)
    (hv : ∀ t ∈ Icc a b, X (γ t) ≠ 0) (hi : InjOn γ (Icc a b))
    {F H : Set Plane} (hF : IsClosed F) (ha : γ a ∈ F) (hb : γ b ∈ F)
    (hdis : Disjoint (γ '' Ioo a b) F) (hJ : Jordan (γ '' Icc a b ∪ F))
    (htr : Hilbert16.Geometry.TransversePiece X H) (hH : Disjoint H F) :
    (γ '' Ioo a b ∩ H).Subsingleton := by
  let S := γ '' Icc a b ∪ F
  let A := inside S
  let B := outside S
  have hsep : SeparatedSides S A B := hJ.separatedSides
  have hs : Ioo a b ⊆ Aligned X γ A B ∪ Aligned X γ B A := by
    intro t ht
    have ht' := Ioo_subset_Icc_self ht
    have hx : γ t ∈ S := .inl ⟨t, ht', rfl⟩
    exact local_alignment ht hX hd (hv t ht') hi hF hdis hsep
      ((jordan_closure hJ).1 hx) ((jordan_closure hJ).2 hx)
  obtain ⟨C, D, h, hal⟩ : ∃ C D, SeparatedSides S C D ∧ Ioo a b ⊆ Aligned X γ C D := by
    rcases isPreconnected_Ioo.subset_or_subset open_aligned open_aligned
      (disjoint_aligned hsep.disj) hs with hh | hh
    · exact ⟨A, B, hsep, hh⟩
    exact ⟨B, A, hsep.symm, hh⟩
  obtain ⟨I, σ, v, rfl, hI, hσ, hvc, hdet⟩ := htr
  have hc : ContinuousOn σ I := fun t ht => (hσ t ht).continuousAt.continuousWithinAt
  have hcX := hX.continuous.comp_continuousOn hc
  have hcont : ContinuousOn (fun t => det (X (σ t)) (v t)) I :=
    (hcX.fst.mul hvc.snd).sub (hcX.snd.mul hvc.fst)
  have hcross (c) (hc : c ∈ I) (hs : σ c ∈ S) :
      (0 < det (X (σ c)) (v c) → ∀ᶠ z in 𝓝 c, (c < z → σ z ∈ C) ∧ (z < c → σ z ∈ D)) ∧
      (det (X (σ c)) (v c) < 0 → ∀ᶠ z in 𝓝 c, (c < z → σ z ∈ D) ∧ (z < c → σ z ∈ C)) := by
    have hn : σ c ∉ F := disjoint_left.mp hH ⟨c, hc, rfl⟩
    obtain ⟨t, ht, he⟩ := hs.resolve_right hn
    have hta : a < t := ht.1.lt_of_ne (fun hh => hn (he ▸ hh ▸ ha))
    have htb : t < b := ht.2.lt_of_ne (fun hh => hn (he ▸ hh.symm ▸ hb))
    have ht' : t ∈ Ioo a b := ⟨hta, htb⟩
    exact aligned_crossing hX ((isOpen_Ioo.eventually_mem ht').mono
      fun s hs => hd s (Ioo_subset_Icc_self hs)) (hv t ht) (hal ht') (hσ c hc) he.symm
  have hsub : (I ∩ σ ⁻¹' S).Subsingleton := by
    by_cases hp : ∀ c ∈ I, 0 < det (X (σ c)) (v c)
    · exact h.at_most_one hI hc (fun c hc hs => (hcross c hc hs).1 (hp c hc))
    push Not at hp
    obtain ⟨c, hc', hnonpos⟩ := hp
    apply h.symm.at_most_one hI hc
    intro t ht hs
    apply (hcross t ht hs).2
    by_contra! hn
    obtain ⟨z, hz, he⟩ := hI.isPreconnected.intermediate_value hc' ht hcont ⟨hnonpos, hn⟩
    exact hdet z hz he
  rintro _ ⟨hx, x, hxm, rfl⟩ _ ⟨hy, y, hym, rfl⟩
  exact congrArg σ (hsub ⟨hxm, .inl (image_mono Ioo_subset_Icc_self hx)⟩
    ⟨hym, .inl (image_mono Ioo_subset_Icc_self hy)⟩)

end DulacOmin.Returns
