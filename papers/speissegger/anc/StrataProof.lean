module
public import StrataPlanar
public import StrataArc
public import StrataAdapted
public import LeafGateProof

/-! # The stratification gives maximal-leaf progression -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Speissegger.Strata
open Question Orders
set_option autoImplicit false

variable {X : Space → Space} {K : Set (Set Plane)} {g : Set Plane → Bool} {H : Set Plane} {z : Plane}

theorem Shape.through (hX : AnalyticField X) (hs : Shape (planeField X) H false)
    (hn : ∀ x ∈ H, planeField X x ≠ 0) (hz : z ∈ H) :
    liftPoint '' H ∈ 𝓝[sphere] (liftPoint z) ∨ localArc X H z := by
  cases hs with
  | band _ _ _ _ ho => exact .inl (lift_neighborhood ho hz)
  | vertical a hi hv =>
    right
    rcases z with ⟨x,y⟩
    obtain ⟨rfl,hy⟩ := hz
    exact local_vertical hX hi.1 hn (fun _ h => not_not.mp (mt (hv _ h).mp (by decide))) hy
  | arc hi hf hv =>
    right
    rcases z with ⟨x,y⟩
    obtain ⟨hx,hq⟩ := hz
    dsimp at hq
    subst y
    exact local_graph hX hi.1 hf hn (fun _ h => not_not.mp (mt (hv _ h).mp (by decide))) hx

theorem Planar.coverage (hX : AnalyticField X) (hk : Planar (planeField X) K g) :
    LeafGate.Coverage X (gates (⋃₀ selected (planeField X) K g true) (decide (X omitted ≠ 0)))
      (interiors (selected (planeField X) K g false)) := by
  constructor
  · have hd := (sphere_partition hk.1).2.2.2
    have he : interiors (selected (planeField X) K g false) ⊆ insert {omitted} (interiors K) := by
      rintro _ ⟨H,hH,rfl⟩
      exact .inr ⟨H,hH.1,rfl⟩
    exact fun H h D k => hd H (he h) D (he k)
  intro p hp hn hm
  have := (hk.cover hX).symm ▸ (show p ∈ {p ∈ sphere | X p ≠ 0} from ⟨hp,hn⟩)
  obtain ⟨D,hD,hp⟩ := this.resolve_left hm
  refine ⟨D,hD,?_⟩
  obtain ⟨H,⟨hH,hn',he⟩,rfl⟩ := hD
  obtain ⟨z,hz,rfl⟩ := hp
  exact (he ▸ (hk.2.2.2 _ hH).2.1 : Shape _ _ false).through hX hn' hz

theorem verified : Claims := by
  intro X hX
  obtain ⟨K,g,h⟩ := planar (intrinsic_tame hX) (velocity_map (planeField X))
  have ha := h.adapted hX
  have hc := h.coverage hX
  refine ⟨K,g,h,sphere_partition h.1,sphere_incident h.2.1,ha,h.cover hX,hc,?_⟩
  exact LeafGate.verified _ _ _ hX (ha.sections _) (fun H hH => Or.inl (ha.signs H hH)) hc

end Speissegger.Strata
