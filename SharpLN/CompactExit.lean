module

public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

/-!
# Counting a level by its exits

A finite sample on level zero can advance simultaneously to
higher levels. A point that reaches the finite exit set may
remain there while the other points advance. Compactness gives
a maximal level. Local injectivity on positive levels prevents
collisions at that level, including collisions with exits.

The intended space is the inverse image of a real line on a
compact piece of a complex curve. This argument only counts
distinct points and does not require a winding number.
-/

namespace SharpLN.CompactExit

open Set Filter
open scoped Topology

set_option autoImplicit false

variable {X ι : Type*} [TopologicalSpace X] [T2Space X] [Finite ι]
  {f : X → ℝ} {D : Set X}

/-- A right inverse near the current level, continuous at that level. -/
def Advances (f : X → ℝ) (x : X) : Prop :=
  ∃ g : ℝ → X, g (f x) = x ∧ ContinuousAt g (f x) ∧ ∀ᶠ t in 𝓝[>] (f x), f (g t) = t

private def states (f : X → ℝ) (D : Set X) (H : ℝ) : Set (ℝ × (ι → X)) :=
  {p | p.1 ∈ Icc 0 H ∧ Function.Injective p.2 ∧
    ∀ i, f (p.2 i) = p.1 ∨ (p.2 i ∈ D ∧ f (p.2 i) ≤ p.1)}

private theorem advance {H : ℝ} {p : ℝ × (ι → X)} (hp : p ∈ states f D H)
    (hh : p.1 < H) (he : ∀ i, p.2 i ∉ D → Advances f (p.2 i)) :
    ∃ q : ℝ × (ι → X), q ∈ states f D H ∧ p.1 < q.1 := by
  have hi (i : ι) : ∃ g : ℝ → X, g p.1 = p.2 i ∧ ContinuousAt g p.1 ∧
      ∀ᶠ t in 𝓝[>] p.1, f (g t) = t ∨ (g t ∈ D ∧ f (g t) ≤ t) := by
    by_cases hd : p.2 i ∈ D
    · refine ⟨fun _ => p.2 i, rfl, continuousAt_const, ?_⟩
      have hle : f (p.2 i) ≤ p.1 := (hp.2.2 i).elim Eq.le And.right
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact Or.inr ⟨hd, hle.trans ht.le⟩
    · have h := he i hd
      rw [Advances, (hp.2.2 i).resolve_right (fun e => hd e.1)] at h
      obtain ⟨g, hg, hc, hh'⟩ := h
      exact ⟨g, hg, hc, hh'.mono (fun _ h' => .inl h')⟩
  choose g hg hc hv using hi
  have hn (i j : ι) : ∀ᶠ t in 𝓝 p.1, g i t = g j t → i = j := by
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ _ => hij
    have hne : g i p.1 ≠ g j p.1 := by rw [hg, hg]; exact hp.2.1.ne hij
    exact ((hc i).ne_iff_eventually_ne (hc j)).1 hne |>.mono fun _ h h' => (h h').elim
  have hinj : ∀ᶠ t in 𝓝 p.1, Function.Injective (fun i => g i t) :=
    eventually_all.mpr fun i => eventually_all.mpr (hn i)
  have ht : ∀ᶠ t in 𝓝[>] p.1, t ∈ Ioo p.1 H := Ioo_mem_nhdsGT hh
  obtain ⟨t, ⟨ht, ht'⟩, ha, hb⟩ := (ht.and
    ((hinj.filter_mono nhdsWithin_le_nhds).and (eventually_all.mpr hv))).exists
  exact ⟨(t, fun i => g i t), ⟨⟨hp.1.1.trans ht.le, ht'.le⟩, ha, hb⟩, ht⟩

omit [Finite ι] in
private theorem maximal_mem (hf : Continuous f) (hD : D.Finite)
    (hinj : ∀ x, 0 < f x → ∃ U ∈ 𝓝 x, InjOn f U)
    {H : ℝ} {p : ℝ × (ι → X)} (hp : p ∈ closure (states f D H)) (hp' : 0 < p.1)
    (hmax : ∀ q ∈ states (ι := ι) f D H, q.1 ≤ p.1) : p ∈ states f D H := by
  have h₁ : p.1 ∈ Icc 0 H :=
    closure_minimal (fun _ h => h.1) (isClosed_Icc.preimage continuous_fst) hp
  have hc (i : ι) : Continuous (fun q : ℝ × (ι → X) => q.2 i) :=
    (continuous_apply i).comp continuous_snd
  have h₂ (i : ι) : f (p.2 i) = p.1 ∨ (p.2 i ∈ D ∧ f (p.2 i) ≤ p.1) := by
    have hd := hf.comp (hc i)
    exact closure_minimal (fun _ h => h.2.2 i)
      ((isClosed_eq hd continuous_fst).union
        ((hD.isClosed.preimage (hc i)).inter (isClosed_le hd continuous_fst))) hp
  refine ⟨h₁, ?_, h₂⟩
  intro i j he
  let l := 𝓝[states (ι := ι) f D H] p
  have : NeBot l := mem_closure_iff_nhdsWithin_neBot.mp hp
  have hs : ∀ᶠ q in l, q ∈ states f D H := self_mem_nhdsWithin
  have hb (k : ι) : ∀ᶠ q in l, q.2 k ∈ D → q.2 k = p.2 k := by
    have h : ∀ᶠ x in 𝓝 (p.2 k), x ∉ D \ {p.2 k} :=
      hD.sdiff.isClosed.isOpen_compl.mem_nhds (by simp)
    filter_upwards [((hc k).continuousAt.eventually h).filter_mono nhdsWithin_le_nhds]
      with q hq hd
    exact Classical.byContradiction fun hn => hq ⟨hd, hn⟩
  have hv : ∀ᶠ q in l, q.2 i = q.2 j := by
    by_cases h : f (p.2 i) = p.1
    · obtain ⟨U, hU, hu⟩ := hinj _ (h.symm ▸ hp')
      have hu' (k : ι) (hk : p.2 k = p.2 i) : ∀ᶠ q in l, q.2 k ∈ U ∧ f (q.2 k) = q.1 := by
        have hv : ∀ᶠ q : ℝ × (ι → X) in 𝓝 p, q.2 k ∈ U :=
          (hc k).continuousAt.preimage_mem_nhds (by rwa [hk])
        filter_upwards [hs, hb k, hv.filter_mono nhdsWithin_le_nhds] with q hq hbk hm
        refine ⟨hm, ?_⟩
        rcases hq.2.2 k with h' | ⟨hd, hle⟩
        · exact h'
        · exact le_antisymm hle (by rw [hbk hd, hk, h]; exact hmax q hq)
      filter_upwards [hu' i rfl, hu' j he.symm] with q hi hj
      exact hu hi.1 hj.1 (hi.2.trans hj.2.symm)
    · have ha (k : ι) (hk : p.2 k = p.2 i) : ∀ᶠ q in l, q.2 k = p.2 i := by
        have hh : f (p.2 k) ≠ p.1 := by rwa [hk]
        have ht := ((hf.comp (hc k)).continuousAt.ne_iff_eventually_ne
          continuous_fst.continuousAt).mp hh
        filter_upwards [hs, hb k, ht.filter_mono nhdsWithin_le_nhds] with q hq hb' ht'
        exact (hb' ((hq.2.2 k).resolve_left ht').1).trans hk
      filter_upwards [ha i rfl, ha j he.symm] with q hi hj
      exact hi.trans hj.symm
  obtain ⟨q, hq, hv'⟩ := (hs.and hv).exists
  exact hq.2.1 hv'

/-- Every sampled starting point can be assigned a distinct exit.
Other points of level zero need not be regular. -/
theorem inject_into_exits [CompactSpace X] (hf : Continuous f) (hD : D.Finite)
    (hinj : ∀ x, 0 < f x → ∃ U ∈ 𝓝 x, InjOn f U)
    (ha : ∀ x, 0 < f x → x ∉ D → Advances f x)
    (z : ι → X) (hz : Function.Injective z) (hfz : ∀ i, f (z i) = 0)
    (hs : ∀ i, z i ∉ D → Advances f (z i)) :
    ∃ y : ι → X, Function.Injective y ∧ ∀ i, y i ∈ D := by
  obtain ⟨b, hb⟩ := isCompact_univ.bddAbove_image hf.continuousOn
  let H := max b 0 + 1
  have hH : 0 < H := (le_max_right b 0).trans_lt (lt_add_one _)
  have hu (x : X) : f x < H :=
    (hb (mem_image_of_mem _ (mem_univ x))).trans_lt ((le_max_left b 0).trans_lt (lt_add_one _))
  let K := states (ι := ι) f D H
  have hK : IsCompact (closure K) := by
    have hbox : IsCompact (Icc 0 H ×ˢ (univ : Set (ι → X))) := isCompact_Icc.prod isCompact_univ
    exact hbox.of_isClosed_subset isClosed_closure
      (closure_minimal (fun _ h => ⟨h.1, mem_univ _⟩) hbox.isClosed)
  have h₀ : (0, z) ∈ K := ⟨⟨le_rfl, hH.le⟩, hz, fun i => .inl (hfz i)⟩
  obtain ⟨q, hq, hq'⟩ := advance h₀ hH hs
  obtain ⟨p, hp, hmax⟩ := hK.exists_isMaxOn ⟨q, subset_closure hq⟩ continuous_fst.continuousOn
  have hm : ∀ u ∈ K, u.1 ≤ p.1 := fun _ h => hmax (subset_closure h)
  have hp' : 0 < p.1 := hq'.trans_le (hm q hq)
  have hk := maximal_mem hf hD hinj hp hp' hm
  have he (i : ι) (hi : p.2 i ∉ D) : f (p.2 i) = p.1 :=
    (hk.2.2 i).resolve_right (fun h => hi h.1)
  refine ⟨p.2, hk.2.1, fun i => ?_⟩
  by_contra hi
  have hlt : p.1 < H := (he i hi) ▸ hu (p.2 i)
  obtain ⟨u, hu', hgt⟩ := advance hk hlt (fun j hj => ha _ ((he j hj).symm ▸ hp') hj)
  exact (hm u hu').not_gt hgt

end SharpLN.CompactExit
