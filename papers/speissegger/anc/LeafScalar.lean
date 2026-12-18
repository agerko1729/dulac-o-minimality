module
public import LeafLimits

/-! # Recovering strict monotonicity from the geometric graph assumption -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
namespace Speissegger.Leaf
open Question
set_option autoImplicit false

variable {I : Set ℝ} {x y f g : ℝ → ℝ}

lemma strict_direction (hi : I.OrdConnected) (hc : ContinuousOn f I)
    (hd : ∀ t ∈ I, HasDerivAt x (f t) t) (hf : ∀ t ∈ I, f t ≠ 0) :
    StrictMonoOn x I ∨ StrictAntiOn x I := by
  have hx : ContinuousOn x I := fun t h => (hd _ h).continuousAt.continuousWithinAt
  rcases nonzero_sign hi.isPreconnected hc hf with hp | hn
  · left
    apply strictMonoOn_of_deriv_pos hi.convex hx
    intro t h
    rw [(hd _ (interior_subset h)).deriv]
    exact hp _ (interior_subset h)
  right
  apply strictAntiOn_of_deriv_neg hi.convex hx
  intro t h
  rw [(hd _ (interior_subset h)).deriv]
  exact hn _ (interior_subset h)

theorem graph_direction (hi : I.OrdConnected) (ho : IsOpen I)
    (hcf : ContinuousOn f I) (hcg : ContinuousOn g I)
    (hf : ∀ t ∈ I, HasDerivAt x (f t) t) (hg : ∀ t ∈ I, HasDerivAt y (g t) t)
    (he : ∀ t ∈ I, f t ≠ 0 ∨ g t ≠ 0)
    (hc : (∃ c : ℝ, ∀ t ∈ I, x t = c) ∨ ∃ k : ℝ → ℝ, ∀ t ∈ I,
      DifferentiableAt ℝ k (x t) ∧ y t = k (x t)) :
    (MonotoneOn x I ∧ (StrictMonoOn y I ∨ StrictAntiOn y I)) ∨
    (StrictMonoOn x I ∨ StrictAntiOn x I) := by
  rcases hc with ⟨c,hc⟩ | ⟨k,hk⟩
  · left
    refine ⟨fun t ht v hv _ => le_of_eq ((hc t ht).trans (hc v hv).symm),
      strict_direction hi hcg hg (fun t ht => ?_)⟩
    have hzero : HasDerivAt x 0 t := (hasDerivAt_const t c).congr_of_eventuallyEq
      (eventually_of_mem (ho.mem_nhds ht) hc)
    exact (he t ht).resolve_left (not_not.mpr ((hf t ht).unique hzero))
  right
  apply strict_direction hi hcf hf
  intro t ht hz
  have h' := (hk t ht).1.hasDerivAt.comp t (hf t ht)
  have hh : HasDerivAt y (deriv k (x t) * f t) t :=
    h'.congr_of_eventuallyEq (eventually_of_mem (ho.mem_nhds ht) fun w hw => (hk w hw).2)
  rw [hz,mul_zero] at hh
  exact ((he t ht).resolve_left (not_not.mpr hz)) ((hg t ht).unique hh)

lemma monotone_embedded {E : Type} [TopologicalSpace E] {γ : ℝ → E} {u : E → ℝ}
    (hi : I.OrdConnected) (hc : ContinuousOn γ I) (hu : ContinuousOn u (γ '' I))
    (hm : StrictMonoOn (u ∘ γ) I) : IsEmbedding (I.domRestrict γ) := by
  have : I.OrdConnected := hi
  let v : I → γ '' I := fun t => ⟨γ t,mem_image_of_mem γ t.property⟩
  have hv : Continuous v := hc.domRestrict.subtype_mk _
  let z : γ '' I → ℝ := (γ '' I).domRestrict u
  have hz : Continuous z := hu.domRestrict
  have hm' : StrictMono (z ∘ v) := fun a b h => hm a.property b.property h
  have hr : range (z ∘ v) = (u ∘ γ) '' I := by
    ext a
    simp [v,z,domRestrict]
  have ht : (range (z ∘ v)).OrdConnected := by
    rw [hr]
    exact (hi.isPreconnected.image _ (hu.comp hc (mapsTo_image γ I))).ordConnected
  exact IsEmbedding.subtypeVal.comp (IsEmbedding.of_comp hv hz (hm'.isEmbedding_of_ordConnected ht))

theorem projected_embedding {E : Type} [TopologicalSpace E] {γ : ℝ → E} {u : E → ℝ}
    (hi : I.OrdConnected) (hc : ContinuousOn γ I) (hu : ContinuousOn u (γ '' I))
    (hm : StrictMonoOn (u ∘ γ) I ∨ StrictAntiOn (u ∘ γ) I) :
    IsEmbedding (I.domRestrict γ) := by
  rcases hm with hp | hn
  · exact monotone_embedded hi hc hu hp
  exact monotone_embedded hi hc hu.neg (fun _ ht _ hv h => neg_lt_neg (hn ht hv h))

end Speissegger.Leaf
