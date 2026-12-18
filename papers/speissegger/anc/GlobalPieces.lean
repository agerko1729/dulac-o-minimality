module

public import GlobalOrbit
public import Speissegger.Cycles.Components
public import Mathlib.Topology.Algebra.Order.UpperLower

@[expose] public section
noncomputable section
open Set DulacOmin
namespace Speissegger.GlobalSections
open Question
open FamilyQuestion (fibre Given Names)
set_option autoImplicit false

open Filter Topology Hilbert16 Hilbert16.Interior.Bridge
variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {V : A × Plane → Plane} {O S : Set (A × Plane)}

/-- Isolated points and ends of graph pieces receive open horizontal
transversals. Only finitely many heights are needed on each fibre. -/
theorem horizontal {X : Plane → Plane} {U : Set Plane} {H : Set ℝ} (hu : IsOpen U)
    (hn : ∀ z ∈ U, (X z).2 ≠ 0) (hf : H.Finite) {p : Plane} (hp : p ∈ U ∩ Prod.snd ⁻¹' H) :
    Transversal X (connectedComponentIn (U ∩ Prod.snd ⁻¹' H) p) := by
  let S := connectedComponentIn (U ∩ Prod.snd ⁻¹' H) p
  have hs : S ⊆ U ∩ Prod.snd ⁻¹' H := connectedComponentIn_subset ..
  have hc : IsPreconnected S := isPreconnected_connectedComponentIn
  have he (x : Plane) (hx : x ∈ S) : x.2 = p.2 :=
    hf.countable.isTotallyDisconnected _ (image_subset_iff.mpr (hs.trans inter_subset_right))
      (hc.image _ continuous_snd.continuousOn) (mem_image_of_mem _ hx) (mem_image_of_mem _ (mem_connectedComponentIn hp))
  let f := fun x : ℝ => (x,p.2)
  let I := Prod.fst '' S
  have hm (t : ℝ) (ht : t ∈ I) : f t ∈ S := by
    obtain ⟨x,hx,rfl⟩ := ht
    have hh : f x.1 = x := Prod.ext rfl (he _ hx).symm
    rwa [hh]
  have hI : IsOpen I := by
    apply isOpen_iff_mem_nhds.mpr
    intro t ht
    have hnear : f ⁻¹' U ∈ 𝓝 t := (continuousAt_id.prodMk continuousAt_const) (hu.mem_nhds (hs (hm t ht)).1)
    obtain ⟨a,b,ht',hk⟩ := mem_nhds_iff_exists_Ioo_subset.mp hnear
    have hl : f '' Ioo a b ⊆ U ∩ Prod.snd ⁻¹' H := image_subset_iff.mpr fun _ h => ⟨hk h,hp.2⟩
    have hj := (isPreconnected_Ioo.image f (continuous_id.prodMk continuous_const).continuousOn).subset_connectedComponentIn
      (mem_image_of_mem _ ht') hl
    rw [← connectedComponentIn_eq (hm t ht)] at hj
    exact mem_of_superset (isOpen_Ioo.mem_nhds ht') (fun x hx => ⟨f x,hj (mem_image_of_mem _ hx),rfl⟩)
  refine ⟨I,fun _ => p.2,hI,(hc.image _ continuous_fst.continuousOn).ordConnected,
    fun _ _ => differentiableAt_const _,?_,?_,?_⟩
  · have he : deriv (fun _ : ℝ => p.2) = fun _ => 0 := funext fun _ => deriv_const _ _
    rw [he]; exact continuousOn_const
  · exact Subset.antisymm (fun x hx => ⟨_,mem_image_of_mem _ hx,Prod.ext rfl (he _ hx).symm⟩)
      (image_subset_iff.mpr hm)
  intro t ht
  simpa [f] using hn (f t) (hs (hm t ht)).1

structure Covering (V : A × Plane → Plane) (O S : Set (A × Plane)) where
  Index : Type
  [finite : Finite Index]
  W : Index → Set (A × Plane)
  named : ∀ i, Definable sourceAtoms (W i)
  inside : ∀ i, W i ⊆ O
  transverse : ∀ i a, Transversal (fun z => V (a,z)) (fibre (W i) a)
  covers : ∀ z ∈ S, ∃ i, z ∈ W i
attribute [instance] Covering.finite

theorem finite_heights (hv : DefMap sourceAtoms univ V)
    (hV : ∀ a, COne.Regular (fun z => V (a,z))) (ho : Definable sourceAtoms O)
    (hop : ∀ a, IsOpen (fibre O a)) (hs : Definable sourceAtoms S)
    (hn : ∀ z ∈ S, z ∈ O ∧ (V z).2 ≠ 0) (hf : ∀ a, (Prod.snd '' fibre S a).Finite) :
    Nonempty (Covering V O S) := by
  let U := O ∩ {z | (V z).2 ≠ 0}
  let D := {w ∈ U | w.2.2 ∈ Prod.snd '' fibre S w.1}
  have hu : Definable sourceAtoms U := ho.inter (hv.snd.test .origin).compl
  have hD : Definable sourceAtoms D := by
    let p := DefMap.var (T := sourceAtoms) (X := (A × Plane) × Plane)
    exact hu.inter ((((p.fst.fst.pair p.snd).test hs).inter (COne.equality p.snd.snd p.fst.snd.snd)).ex)
  have hU (a) : IsOpen (fibre U a) := by
    apply isOpen_iff_mem_nhds.mpr
    rintro z ⟨hz,hz'⟩
    exact inter_mem ((hop a).mem_nhds hz) (((hV a z (fun he => hz' (congrArg Prod.snd he))).continuousAt.snd).eventually_ne hz')
  obtain ⟨K⟩ := pieces source_tests hD
  let _ := K.finite
  refine ⟨⟨K.Index,Cycles.saturated K,Cycles.saturation_definable _ hD,?_,?_,?_⟩⟩
  · rintro i ⟨a,z⟩ h
    exact ((Cycles.saturation_cover K a z).mpr ⟨i,h⟩).1.1
  · intro i a
    change Transversal _ (sliceAt (Cycles.saturated K i) a)
    rcases Cycles.saturated_fiber K i a with he | ⟨p,hp,he⟩
    · rw [he]; exact Transversal.empty
    rw [he]; exact horizontal (hU a) (fun _ h => h.2) (hf a) hp
  rintro ⟨a,z⟩ h
  exact (Cycles.saturation_cover K a z).mp ⟨hn _ h,mem_image_of_mem _ h⟩

end Speissegger.GlobalSections
