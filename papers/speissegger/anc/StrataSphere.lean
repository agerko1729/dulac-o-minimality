module
public import StrataQuestion
public import Speissegger.AnswerAdapted
public import Speissegger.Example.Field

/-! # Incidence and regularity after the one-point compactification -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Speissegger.Strata
open Question Orders
set_option autoImplicit false

variable {X : Space → Space} {K : Set (Set Plane)} {g : Set Plane → Bool}
  {H : Set Plane} {p : Space} {z : Plane}

theorem lift_injective : Function.Injective liftPoint :=
  (show Function.LeftInverse position liftPoint from position_lift).injective

theorem lift_continuous : Continuous liftPoint :=
  continuous_iff_continuousAt.mpr fun _ => (Sphere.analytic_embed analyticAt_id).continuousAt

theorem position_continuous (z : Plane) : ContinuousAt position (liftPoint z) := by
  rw [position_eq]
  exact flip.continuous.continuousAt.comp (Sphere.analytic_read axis_mem (axis_visible z)).continuousAt

theorem lift_regular (hX : AnalyticField X) (z : Plane) :
    planeField X z ≠ 0 ↔ X (liftPoint z) ≠ 0 := by
  rw [Example.ordinary_velocity]
  exact not_congr (Sphere.velocity_zero (hX.1 _ (Sphere.embed_mem z)))

theorem lift_ne (z : Plane) : liftPoint z ≠ omitted := Sphere.embed_ne z

theorem position_inv (hp : p ∈ sphere) (hk : p ≠ omitted) : liftPoint (position p) = p :=
  Sphere.embed_project hp hk

theorem lift_neighborhood (ho : IsOpen H) (hz : z ∈ H) :
    liftPoint '' H ∈ 𝓝[sphere] (liftPoint z) := by
  have hm := (position_continuous z) (ho.mem_nhds ((position_lift z).symm ▸ hz))
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds hm,
    mem_nhdsWithin_of_mem_nhds (eventually_ne_nhds (lift_ne z))] with p hp hk hne
  exact ⟨position p,hk,position_inv hp hne⟩

theorem lift_closure (H : Set Plane) (z : Plane) :
    liftPoint z ∈ closure (liftPoint '' H) ↔ z ∈ closure H := by
  constructor
  · intro h
    apply mem_closure_iff_nhds.mpr
    intro U hU
    have hk := (position_continuous z) (show U ∈ 𝓝 (position (liftPoint z)) by rwa [position_lift])
    obtain ⟨_,hm,y,hy,rfl⟩ := mem_closure_iff_nhds.mp h _ hk
    exact ⟨y,position_lift y ▸ hm,hy⟩
  exact fun h => (mapsTo_image liftPoint H).closure lift_continuous h

theorem sphere_incident (h : Incident K) : Incident (insert {omitted} (interiors K)) := by
  rintro H hH D hD ⟨p,hp,hp'⟩
  rcases hD with rfl | ⟨D,hD,rfl⟩
  · subst p
    exact singleton_subset_iff.mpr hp'
  obtain ⟨z,hz,rfl⟩ := hp
  rcases hH with rfl | ⟨H,hH,rfl⟩
  · rw [closure_singleton] at hp'
    exact (lift_ne z hp').elim
  have hs := h H hH D hD ⟨z,hz,(lift_closure H z).mp hp'⟩
  rintro _ ⟨y,hy,rfl⟩
  exact (lift_closure H y).mpr (hs hy)

theorem north_mem : omitted ∈ sphere := by simp [sphere,omitted,dot]

theorem sphere_partition (h : Partition K univ) :
    Partition (insert {omitted} (interiors K)) sphere := by
  refine ⟨(h.1.image _).insert _,Subset.antisymm ?_ ?_,?_,?_⟩
  · rintro p ⟨H,(rfl | ⟨H,_,rfl⟩),hp⟩
    · exact singleton_subset_iff.mpr north_mem hp
    exact lift_subset H hp
  · intro p hp
    by_cases hn : p = omitted
    · exact ⟨_,.inl rfl,hn⟩
    obtain ⟨H,hH,hq⟩ := (show position p ∈ ⋃₀ K by rw [h.2.1]; exact mem_univ _)
    exact ⟨liftPoint '' H,.inr ⟨H,hH,rfl⟩,position p,hq,position_inv hp hn⟩
  · rintro _ (rfl | ⟨H,hH,rfl⟩)
    · exact singleton_nonempty _
    exact (h.2.2.1 H hH).image _
  rintro _ (rfl | ⟨H,hH,rfl⟩) _ (rfl | ⟨D,hD,rfl⟩) hn
  · exact (hn rfl).elim
  · exact disjoint_left.mpr fun _ hp ⟨z,_,he⟩ => lift_ne z (he.trans hp)
  · exact disjoint_left.mpr fun _ ⟨z,_,he⟩ hp => lift_ne z (he.trans hp)
  apply disjoint_left.mpr
  rintro _ ⟨z,hz,rfl⟩ ⟨y,hy,he⟩
  have hd := h.2.2.2 H hH D hD (fun e => hn (congrArg (fun s => liftPoint '' s) e))
  exact disjoint_left.mp hd hz (lift_injective he ▸ hy)

end Speissegger.Strata
