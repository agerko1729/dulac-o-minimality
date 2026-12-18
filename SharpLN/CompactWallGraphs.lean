module

public import SharpLN.ExhaustedWalls
public import SharpLN.IsolatedLimits

@[expose] public section

/-!
# Compact presentations of the ordered heights (§8.1)

Globally label the sheets of the limiting relation by
rank. The sections have compact presentations after
closure, with no additional points over the base.
Their number is bounded using one compact level.
-/

namespace SharpLN.Presentation

open LN Filtration Set

set_option autoImplicit false

noncomputable section

variable {n k F D : ℕ} {B : Set (RealSpace n)} {f : Fin k → RealSpace n → ℝ}
variable {R : Blocks} {E : ℕ → ℕ} {K : Compact (n+1)}

theorem wall_count_le_components (hb : B.Nonempty) (hc : ∀ i, ContinuousOn (f i) B)
    (hd : ∀ x ∈ B, Function.Injective (fun i => f i x)) : (k : ℕ∞) ≤ b₀ (walls B f) := by
  obtain ⟨x,hx⟩ := hb
  let W := walls B f
  have hW (i) : Fin.snoc x (f i x) ∈ sectionGraph B (f i) := by simp [sectionGraph,hx]
  have hi (i) : sectionGraph B (f i) ⊆ W := subset_iUnion (fun i => sectionGraph B (f i)) i
  let z (i : Fin k) : W := ⟨_,hi i (hW i)⟩
  have ht : Function.Injective (fun i => ConnectedComponents.mk (z i)) := by
    intro i j he
    have hm := (wall_selection hc hd j (hi j) subset_rfl).2 _ (hW j)
    rw [connectedComponentIn_eq_image (hi j (hW j))] at hm
    have hu := hm ⟨z i,ConnectedComponents.coe_eq_coe'.mp he,rfl⟩
    exact hd x hx (by simpa [z] using hu.2)
  simpa [b₀,W] using ENat.card_le_card_of_injective ht

theorem SourceEstimate.wall_count (h : SourceEstimate R E) (hn : n+1 ≤ F)
    (hk : K ∈ family (sources R) (n+1) F D) (hK : (K : Set (RealSpace (n+1))) ⊆ Icc 0 1)
    (hp : Exhausted R B F D) (hb : B.Nonempty)
    (hc : ∀ i, ContinuousOn (f i) B) (ho : ∀ x ∈ B, StrictMono (fun i => f i x))
    (hw : (K : Set (RealSpace (n+1))) ∩ Fin.init ⁻¹' B = walls B f) :
    k ≤ restrictDegree E F D := by
  obtain ⟨p,_,hp,he⟩ := hp
  obtain ⟨x,hx⟩ := hb
  rw [← he] at hx
  obtain ⟨j,hj⟩ := mem_iUnion.mp hx
  let T := (p j : Set (RealSpace n))
  have hsub : T ⊆ B := fun _ hy => he ▸ mem_iUnion_of_mem j hy
  have ht := wall_count_le_components (f := f) (show T.Nonempty from ⟨x,hj⟩)
    (fun i => (hc i).mono hsub) (fun x hx => (ho x (hsub hx)).injective)
  have hi : walls T f = (Presentation.restrictCompact K (p j) : Set (RealSpace (n+1))) := by
    ext z
    change z ∈ walls T f ↔ z ∈ Presentation.restrictCompact K (p j)
    rw [mem_restrictCompact hK]
    constructor
    · intro hh
      obtain ⟨i,hi⟩ := mem_iUnion.mp hh
      have hz : z ∈ walls B f := mem_iUnion_of_mem i ⟨hsub hi.1,hi.2⟩
      rw [← hw] at hz
      exact ⟨hz.1,hi.1⟩
    · rintro ⟨hz,ht⟩
      have hv : z ∈ walls B f := by rw [← hw]; exact ⟨hz,hsub ht⟩
      obtain ⟨i,hi⟩ := mem_iUnion.mp hv
      exact mem_iUnion_of_mem i ⟨ht,hi.2⟩
  rw [hi] at ht
  exact_mod_cast ht.trans (family_components (h.restrictCompact hn hk (hp j)))

theorem compact_sections {s : B → Finset ℝ} (hb : IsConnected B) (hs : HeightFamily s)
    (hf : ∀ x, fiber (K : Set (RealSpace (n+1))) x.val = (s x : Set ℝ)) :
    ∃ k, ∃ f : Fin k → RealSpace n → ℝ,
      (∀ i, ContinuousOn (f i) B) ∧ (∀ x ∈ B, StrictMono (fun i => f i x)) ∧
        (K : Set (RealSpace (n+1))) ∩ Fin.init ⁻¹' B = walls B f := by
  classical
  have : PreconnectedSpace B := Subtype.preconnectedSpace hb.2
  obtain ⟨x,hx⟩ := hb.1
  let x₀ : B := ⟨x,hx⟩
  obtain ⟨g,hg,hr⟩ := hs.sections x₀
  let f i x := if h : x ∈ B then g i ⟨x,h⟩ else 0
  have he (i) (y : B) : f i y.val = g i y := by simp [f,y.property]
  refine ⟨_,f,fun i => ?_,fun y hy => ?_,?_⟩
  · apply continuousOn_iff_continuous_domRestrict.mpr
    have he' : B.domRestrict (f i) = g i := funext (he i)
    rw [he']
    exact hg i
  · have he' (i) : f i y = g i ⟨y,hy⟩ := he i ⟨y,hy⟩
    simp_rw [he']
    exact (hr _).1
  · ext z
    constructor
    · rintro ⟨hz,hy⟩
      let y : B := ⟨Fin.init z,hy⟩
      have ht : z (Fin.last n) ∈ fiber (K : Set (RealSpace (n+1))) y.val := by simpa [fiber,y] using hz
      rw [hf, ← (hr y).2] at ht
      obtain ⟨i,hi⟩ := ht
      exact mem_iUnion_of_mem i ⟨hy, ((he i y).trans hi).symm⟩
    · intro hh
      obtain ⟨i,hi⟩ := mem_iUnion.mp hh
      let y : B := ⟨Fin.init z,hi.1⟩
      have ht : z (Fin.last n) ∈ fiber (K : Set (RealSpace (n+1))) y.val := by
        rw [hf, ← (hr y).2]
        exact ⟨i,(hi.2.trans (he i y)).symm⟩
      exact ⟨by simpa [fiber,y] using ht,hi.1⟩

theorem SourceEstimate.compact_walls (h : SourceEstimate R E) (hn : n+1 ≤ F)
    (hk : K ∈ family (sources R) (n+1) F D) (hK : (K : Set (RealSpace (n+1))) ⊆ Icc 0 1)
    (hp : Exhausted R B F D) (hb : IsConnected B)
    {s : B → Finset ℝ} (hs : HeightFamily s)
    (hf : ∀ x, fiber (K : Set (RealSpace (n+1))) x.val = (s x : Set ℝ)) :
    ∃ k ≤ restrictDegree E F D, ∃ (f : Fin k → RealSpace n → ℝ) (W : Fin k → Compact (n+1)),
      (∀ x ∈ B, StrictMono (fun i => f i x)) ∧
      (K : Set (RealSpace (n+1))) ∩ Fin.init ⁻¹' B = walls B f ∧
      ∀ i, ContinuousOn (f i) B ∧
        W i ∈ family (sources R) (n+1) (restrictFormat F) (restrictDegree E F D) ∧
        (W i : Set (RealSpace (n+1))) ⊆ K ∧
        (W i : Set (RealSpace (n+1))) ∩ Fin.init ⁻¹' B = sectionGraph B (f i) := by
  obtain ⟨k,f,hc,ho,he⟩ := compact_sections hb hs hf
  have hh (i) : closure (sectionGraph B (f i)) ⊆ K := by
    apply closure_minimal _ K.isCompact.isClosed
    intro z hz
    have ht : z ∈ walls B f := mem_iUnion_of_mem i hz
    rw [← he] at ht
    exact ht.1
  have ha (i) := K.isCompact.of_isClosed_subset isClosed_closure (hh i)
  let W (i : Fin k) : Compact (n+1) := ⟨_,ha i⟩
  refine ⟨k,h.wall_count hn hk hK hp hb.1 hc ho he,f,W,ho,he,fun i =>
    ⟨hc i,?_,hh i,section_closure (hc i)⟩⟩
  exact (h.exhausted_wall hn hk hK hp hc ho he i).closure (ha i)

end

end SharpLN.Presentation
