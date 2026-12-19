module

public import SharpLN.Sectors

/-!
# Connectedness of lifted sign cells

Projection is open on a fixed profile. The fibers are intervals
or points and the projection is surjective if the profile occurs.
These facts give preconnectedness without sorting all the roots.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN.Delineation

open Set Filter Polynomial
open scoped Topology

noncomputable section

variable {σ Y : Type*} [TopologicalSpace Y] {v : Y → σ → ℝ}
    {P : Finset (Family σ)} {d : ℕ}

theorem System.fixed {x : Y} {s : ℝ} (H : System P v) (hs : s ∉ realRoots P (v x)) :
    ∀ᶠ z : Y × ℝ in 𝓝 (x,s), profile P (v x) s (v z.1) z.2 := by
  refine (eventually_all_finset _).mpr fun p hp => ?_
  by_cases he : (fiber p (v x)).eval s = 0
  · have hn : specialize p (v x) = 0 := by
      by_contra! hb
      have hz : (s : ℂ) ∈ rootsAt p v x := mem_iff.mpr ⟨hb, by simp [specialize_real, he]⟩
      exact hs (realRoots_iff.mpr ⟨_, hp, real_mem.mp hz⟩)
    refine Eventually.of_forall fun z => ?_
    have he' : (fiber p (v z.1)).eval z.2 = 0 := by
      apply Complex.ofReal_eq_zero.mp
      rw [← specialize_real, ((H.single _ hp).null x z.1).mp hn, eval_zero]
    rw [he, he']
    exact SignsEq.refl _
  · have hc : Continuous (fun z : Y × ℝ => (fiber p (v z.1)).eval z.2) :=
      real_cont p (H.cont.comp continuous_fst) continuous_snd
    exact (hc.tendsto _).eventually (SignsEq.near he)

theorem System.lifts (H : System P v) (x : Y) (s : ℝ) :
    ∃ g : Y → ℝ, Tendsto g (𝓝 x) (𝓝 s) ∧
      ∀ᶠ y in 𝓝 x, profile P (v x) s (v y) (g y) := by
  by_cases he : s ∈ realRoots P (v x)
  · obtain ⟨p, hp, hz⟩ := realRoots_iff.mp he
    have ht := (real_mem (v := v) (x := x)).mpr hz
    exact ⟨_, (H.single p hp).branch_limit H.cont ht, (H.branch_profile hp ht).mono fun _ hy => hy.2⟩
  · exact ⟨fun _ => s, tendsto_const_nhds,
      (tendsto_id.prodMk_nhds tendsto_const_nhds).eventually (H.fixed he)⟩

def lift (P : Finset (Family σ)) (v : Y → σ → ℝ) (x : Y) (s : ℝ) : Set (Y × ℝ) :=
  {z | profile P (v x) s (v z.1) z.2}

theorem System.fst_open (H : System P v) (x : Y) (s : ℝ) {U : Set (Y × ℝ)} (hU : IsOpen U) :
    IsOpen (Prod.fst '' (lift P v x s ∩ U)) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro y ⟨⟨z,t⟩, ⟨he,hu⟩, rfl⟩
  obtain ⟨g, hg, he'⟩ := H.lifts z t
  filter_upwards [he', (tendsto_id.prodMk_nhds hg).eventually (hU.mem_nhds hu)] with w hw hw'
  exact ⟨(w,g w), ⟨he.trans hw, hw'⟩, rfl⟩

theorem System.preconnected [PreconnectedSpace Y] (H : System P v) (h : Full P d) (x : Y) (s : ℝ) :
    IsPreconnected (lift P v x s) := by
  let A := lift P v x s
  intro U V hU hV hcover h₁ h₂
  let L := Prod.fst '' (A ∩ U)
  let R := Prod.fst '' (A ∩ V)
  have hs : univ ⊆ L ∪ R := by
    intro z _
    obtain ⟨t,ht⟩ := H.transport h x z s
    have hm : (z,t) ∈ A := ht
    rcases hcover hm with hl | hr
    · exact Or.inl ⟨_, ⟨hm,hl⟩, rfl⟩
    · exact Or.inr ⟨_, ⟨hm,hr⟩, rfl⟩
  obtain ⟨y,_,hl,hr⟩ := isPreconnected_univ L R (H.fst_open x s hU) (H.fst_open x s hV) hs
    (by simpa only [univ_inter] using h₁.image Prod.fst) (by simpa only [univ_inter] using h₂.image Prod.fst)
  let g := fun t : ℝ => (y,t)
  have hc : Continuous g := continuous_const.prodMk continuous_id
  have hA : (g ⁻¹' A).OrdConnected := by
    constructor
    intro a ha b hb t ht
    exact profile.trans ha (h.interval (ha.symm.trans hb) ht)
  have hit (W : Set (Y × ℝ)) (hw : y ∈ Prod.fst '' (A ∩ W)) :
      (g ⁻¹' A ∩ g ⁻¹' W).Nonempty := by
    obtain ⟨⟨z,t⟩,hz,he⟩ := hw
    cases he
    exact ⟨t,hz⟩
  obtain ⟨t,ht,hw⟩ := hA.isPreconnected _ _ (hU.preimage hc) (hV.preimage hc)
    (fun _ ht => hcover ht) (hit _ hl) (hit _ hr)
  exact ⟨g t,ht,hw⟩

end
end SharpLN.Delineation
