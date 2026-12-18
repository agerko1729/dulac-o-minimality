module

public import SharpLN.RootPersistence

/-!
# Moving a finite collection of distinct roots

Persistence and locally constant cardinality suffice for local
matching. The closest-point choice is used only near the specified
base point. It need not continue along a closed loop.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN.Delineation

open Set Filter Metric
open scoped Topology

noncomputable section

variable {X Z : Type*} [TopologicalSpace X] [MetricSpace Z]
  {r : X → Finset Z} {x : X} {z : Z}

def Continues (r : X → Finset Z) (x : X) : Prop :=
  ∀ z ∈ r x, ∀ V ∈ 𝓝 z, ∀ᶠ y in 𝓝 x, ∃ w ∈ r y, w ∈ V

def closest (s : Finset Z) (z : Z) : Z :=
  if h : s.Nonempty then (Finset.exists_min_image s (dist · z) h).choose else z

theorem closest_spec {s : Finset Z} (h : s.Nonempty) (z : Z) :
    closest s z ∈ s ∧ ∀ t ∈ s, dist (closest s z) z ≤ dist t z := by
  unfold closest
  rw [dite_eq_left h]
  exact (Finset.exists_min_image s (dist · z) h).choose_spec

theorem closest_eq {s : Finset Z} (hz : z ∈ s) : closest s z = z := by
  apply dist_le_zero.mp
  simpa using (closest_spec ⟨z, hz⟩ z).2 z hz

theorem Continues.follows (h : Continues r x) (hz : z ∈ r x) :
    Tendsto (fun y => closest (r y) z) (𝓝 x) (𝓝 z) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [h z hz (ball z ε) (ball_mem_nhds _ he)] with y hy
  obtain ⟨t, ht, hdist⟩ := hy
  exact ((closest_spec ⟨_, ht⟩ z).2 t ht).trans_lt hdist

theorem Continues.bijection (h : Continues r x)
    (hc : ∀ᶠ y in 𝓝 x, (r y).card = (r x).card) :
    ∀ᶠ y in 𝓝 x, BijOn (closest (r y)) (↑(r x) : Set Z) (↑(r y) : Set Z) := by
  classical
  have hi : ∀ᶠ y in 𝓝 x, ∀ a ∈ r x, ∀ b ∈ r x, a ≠ b → closest (r y) a ≠ closest (r y) b := by
    refine (eventually_all_finset _).mpr fun a ha => (eventually_all_finset _).mpr fun b hb => ?_
    by_cases he : a = b
    · exact Eventually.of_forall fun _ hn => (hn he).elim
    have hn := ((h.follows ha).prodMk_nhds (h.follows hb)).eventually
      ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds he)
    exact hn.mono fun _ hy _ => hy
  filter_upwards [hi, hc] with y hi hc
  have hinj : InjOn (closest (r y)) (r x) := fun a ha b hb he =>
    Classical.byContradiction fun hab => hi a ha b hb hab he
  have hm : MapsTo (closest (r y)) (r x) (r y) := by
    intro a ha
    have hy := Finset.card_pos.mp (hc.symm ▸ Finset.card_pos.mpr ⟨a, ha⟩)
    exact (closest_spec hy a).1
  have he : (r x).image (closest (r y)) = r y :=
    Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr hm)
      (by rw [Finset.card_image_of_injOn hinj, hc])
  exact ⟨hm, hinj, by intro a ha; exact Finset.mem_image.mp (he.symm ▸ ha)⟩

theorem Continues.near_match (h : Continues r x)
    (hc : ∀ᶠ y in 𝓝 x, (r y).card = (r x).card) (z : Z) :
    ∀ᶠ w : X × Z in 𝓝 (x,z), w.2 ∈ r w.1 → w.2 = closest (r w.1) z := by
  have he : ∀ᶠ w : X × Z in 𝓝 (x,z), ∀ t ∈ r x, t ≠ z → closest (r w.1) t ≠ w.2 := by
    refine (eventually_all_finset _).mpr fun t ht => ?_
    by_cases hne : t = z
    · exact Eventually.of_forall fun _ hn => (hn hne).elim
    have hl := (h.follows ht).comp (continuous_fst.tendsto (x,z))
    have hn := (hl.prodMk_nhds (continuous_snd.tendsto (x,z))).eventually
      ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds hne)
    exact hn.mono fun _ hy _ => hy
  filter_upwards [he, (continuous_fst.tendsto (x,z)).eventually (h.bijection hc)] with w he hb hm
  obtain ⟨t, ht, heq⟩ := hb.2.2 hm
  have ht' : t = z := Classical.byContradiction fun hn => he t ht hn heq
  exact ht' ▸ heq.symm

/-- Two continuations of a root coincide locally. -/
theorem Continues.unique (h : Continues r x)
    (hc : ∀ᶠ y in 𝓝 x, (r y).card = (r x).card)
    {f : X → Z} (hf : Tendsto f (𝓝 x) (𝓝 z)) (hm : ∀ᶠ y in 𝓝 x, f y ∈ r y) :
    ∀ᶠ y in 𝓝 x, f y = closest (r y) z := by
  filter_upwards [(tendsto_id.prodMk_nhds hf).eventually (h.near_match hc z), hm] with y he hy
  exact he hy

end
end SharpLN.Delineation
