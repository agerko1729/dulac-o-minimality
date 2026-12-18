module

public import GlobalFrames
public import GlobalTest

@[expose] public section
noncomputable section
open Set DulacOmin
namespace Speissegger.GlobalSections
open Question
open FamilyQuestion (fibre Given Names)
set_option autoImplicit false

open Topology Filter
open Sphere (paint chartField read paint_visible)
open CycleQuestion (Orbit LimitCycle)
open FamilyQuestion (expanded names)
variable {X : Space → Space} {n : Space}

theorem live_limit (ht : Sphere.Tangent X) (hn : n ∈ sphere) (C : Set Plane)
    (hc : Moving (chartField n X) C) :
    LimitCycle (Live (chartField n X)) (chartField n X) C ↔
    LimitCycle (live sphere X) X (paint n '' C) := by
  constructor
  · rintro ⟨_,U,ho,hs,hu⟩
    let W := (read n ⁻¹' U) \ {pole n}
    refine ⟨round_paint ht hn hc,interior W,isOpen_interior,?_,fun D hD hsub => ?_⟩
    · rintro _ ⟨z,hz,rfl⟩
      have hv := paint_visible hn z
      have hh : read n (paint n z) ∈ U := by rw [Sphere.read_paint hn]; exact hs hz
      exact mem_interior_iff_mem_nhds.mpr (inter_mem ((Sphere.read_continuousAt hn hv) (ho.mem_nhds hh))
        (isOpen_compl_singleton.mem_nhds hv.2))
    have hm : D ⊆ W := hsub.trans interior_subset
    have hp : pole n ∉ D := fun k => (hm k).2 rfl
    have hd : Round X D := hD
    have he := hu _ (hd.read ht hn hp)
      (show read n '' D ⊆ U from image_subset_iff.mpr (fun _ h => (hm h).1))
    rw [← SphereCycles.image_read hn (hd.sphere.visible hp),he]
  rintro ⟨_,U,ho,hs,hu⟩
  refine ⟨hc,paint n ⁻¹' U,ho.preimage (SphereCycles.paint_continuous n),image_subset_iff.mp hs,
    fun D hD hsub => ?_⟩
  have he := hu _ (round_paint ht hn hD) (image_subset_iff.mpr hsub)
  rw [← SphereCycles.image_paint hn D,he,SphereCycles.image_paint hn]

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {V : A × Space → Space} {D : Set (A × Space)} {W : Set (A × Plane)} {U : Set (ℝ → ℝ)}

theorem sphere_view (hr : FamilyQuestion.Spherical D V)
    (hp : COne.Spherical.ProjectedData (D.indicator V)) (hn : n ∈ sphere)
    (hs : W ⊆ allowed (D.indicator V) n) (a : A)
    (ht : Transversal (chartField n (fun z => D.indicator V (a,z))) (fibre W a)) :
    View V D sphere (fromChart n) (chartField n (fun z => D.indicator V (a,z))) a W := by
  refine ⟨SphereCycles.paint_continuous n,SphereCycles.paint_injective hn,
    projected_regular hp a n hn,ht,sphere_mask hr a,
    fun C hc => (sphere_mask hr a _).mpr (round_paint (hp.tangent a) hn hc),?_,?_,?_⟩
  · rintro C hc ⟨_,hpt,x,hx,rfl⟩
    have hh := (sphere_mask hr a C).mp hc
    have hmiss : pole n ∉ C := fun hi => hs hx ⟨C,hh,hi,hpt⟩
    exact ⟨_,hh.read (hp.tangent a) hn hmiss,SphereCycles.image_read hn (hh.sphere.visible hmiss)⟩
  · intro C hc
    exact (live_limit (hp.tangent a) hn C hc).trans (transfer_limits (sphere_mask hr a) _).symm
  intro H x hh
  obtain ⟨T,η,⟨hT,hd,hg,hi,hm⟩,he⟩ := (LocalCycles.painted_passage hn (hp.tangent a) _ _ _ _).mpr hh
  exact ⟨T,η,⟨hT,hd,hg,fun t h => ⟨(hi t h).1.1,(hi t h).2⟩,hm⟩,he⟩

theorem sphere_report (hL : Interprets sourceAtoms (expanded U)) (hr : FamilyQuestion.Spherical D V)
    (hp : COne.Spherical.ProjectedData (D.indicator V)) (hn : n ∈ sphere)
    (hw : Definable sourceAtoms W) (hs : W ⊆ allowed (D.indicator V) n)
    (ht : ∀ a, Transversal (chartField n (fun z => D.indicator V (a,z))) (fibre W a)) :
    Report (expanded U) V D sphere (fromChart n) (fun a => chartVelocity n (fun z => V (a,z))) W := by
  have hj (a) := sphere_view hr hp hn hs a (ht a)
  refine ⟨names hw,?_,fun a C h => (hj a).once C h,?_⟩
  · intro a
    have hm (x : Plane) (hx : x ∈ fibre W a) : (a,paint n x) ∈ D := by
      by_contra he
      exact ((Sphere.chart_regular (hp.tangent a) hn x).mp ((ht a).live hx).2)
        (indicator_of_notMem he V)
    refine ⟨?_,by rintro _ ⟨x,hx,rfl⟩; exact ⟨(paint_visible hn x).1,hm x hx⟩⟩
    change Transversal (chartVelocity n (fun z => V (a,z))) (fibre W a)
    rw [chartVelocity_eq hn]
    apply (ht a).transfer
    intro x hx
    simp only [chartField,indicator_of_mem (hm x hx)]
  intro B _ _ _ R hR
  exact ⟨names (spherical_graph hp hn hw (fun a => (ht a).connected) (hR.definable hL)),
    fun b a u v w => unique_return hp hn b a u v w (ht a).project,
    fun b a u => (hj a).fixed b u,fun b a ho u => (hj a).isolated b u ho⟩

end Speissegger.GlobalSections
