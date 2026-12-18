module

public import GlobalTest
public import GlobalNet
public import GlobalReturn

@[expose] public section
noncomputable section
open Set DulacOmin
namespace Speissegger.GlobalSections
open Question
open FamilyQuestion (fibre Given Names)
set_option autoImplicit false

open FamilyQuestion (expanded names)
variable {A B : Type} {V : A × Plane → Plane}
    {D W : Set (A × Plane)} {R : Set ((B × A) × Plane)}

theorem plane_view (hr : FamilyQuestion.Planar D V) (a : A)
    (ht : Transversal (fun z => D.indicator V (a,z)) (fibre W a)) :
    View V D univ id (fun z => D.indicator V (a,z)) a W := by
  refine ⟨continuous_id,Function.injective_id,COne.RegularDomain.extended hr a,ht,plane_mask hr a,
    fun C hc => ?_,fun C hc _ => ⟨C,(plane_mask hr a C).mp hc,image_id C⟩,fun C _ => ?_,?_⟩
  · rw [image_id]
    exact (plane_mask hr a C).mpr hc
  · rw [image_id]
    exact (transfer_limits (plane_mask hr a) C).symm
  intro H x hh
  exact (LocalCycles.identity_passage _ _ _ _ _).mpr hh

theorem plane_single (hr : ∀ a, COne.Regular (fun z => V (a,z)))
    (b : B) (a : A) (u v w : ℝ) (hp : InjOn Prod.fst (fibre W a))
    (hv : ((b,a),u,v) ∈ LocalCycles.graph V univ univ id W R)
    (hw : ((b,a),u,w) ∈ LocalCycles.graph V univ univ id W R) : v = w := by
  obtain ⟨x,y,hx,hy,hu,he,T,η,⟨hT,hd,hn,hi,_⟩,h₀,h₁,_⟩ := hv
  obtain ⟨q,z,hq,hz,hq',he',t,γ,⟨ht,hk,hj,hl,_⟩,k₀,k₁,_⟩ := hw
  have hjx : q = x := hp hq hx (hq'.trans hu.symm)
  subst q
  let X := fun z => V (a,z)
  have hη : ∀ s ∈ Icc 0 (min T t), COne.Solution X η s := by
    intro s hs
    have h := Icc_subset_Icc_right (min_le_left ..) hs
    exact ⟨hd s h,hr a _ (hn s h)⟩
  have hγ : ∀ s ∈ Icc 0 (min T t), COne.Solution X γ s := by
    intro s hs
    have h := Icc_subset_Icc_right (min_le_right ..) hs
    exact ⟨hk s h,hr a _ (hj s h)⟩
  have hh := COne.Solution.unique hη hγ (h₀.trans k₀.symm)
    (right_mem_Icc.mpr (le_min hT.le ht.le))
  rcases lt_trichotomy T t with hh' | rfl | hh'
  · rw [min_eq_left hh'.le,h₁] at hh
    exact ((hl T ⟨hT,hh'⟩).2 ⟨y,hy,hh⟩).elim
  · rw [min_self,h₁,k₁] at hh
    exact he.symm.trans ((congrArg Prod.fst hh).trans he')
  rw [min_eq_right hh'.le,k₁] at hh
  exact ((hi t ⟨ht,hh'⟩).2 ⟨z,hz,hh.symm⟩).elim

variable [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A] {U : Set (ℝ → ℝ)}

theorem planar_graph [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
    (hv : Subanalytic.Global (graphOn D V)) (hr : COne.RegularDomain D V)
    (hw : Definable sourceAtoms W) (hc : ∀ a, IsPreconnected (fibre W a))
    (hh : Definable sourceAtoms R) :
    Definable sourceAtoms (LocalCycles.graph (D.indicator V) univ univ id W R) := by
  let p := (DefMap.var (T := sourceAtoms) (X := B × A)).snd
  let G := gate (B := B) id W
  have hg : Definable sourceAtoms G := gate_named DefMap.var hw
  have hj : ∀ ba, IsPreconnected (fibre G ba) := fun ba => (hc ba.2).image id continuousOn_id
  have he : Definable sourceAtoms (FamilyQuestion.marked
      (fun w : (B × A) × Plane => D.indicator V (w.1.2,w.2)) G (R \ G) univ) := by
    rw [FamilyQuestion.plane_graph]
    exact COne.global_marks source_tests (COne.pull_monotone (COne.monotone_family hv hr) p)
      (fun q => hr.extended q.2) ((COne.parameterMap_definable p).map (COne.indicator_definable hv.definable))
      hg (hh.inter hg.compl) hj (fun _ => Set.disjoint_left.mpr fun _ ht => ht.2)
  exact graph_named DefMap.var hw hh he.ex

theorem smooth_plane (hL : Interprets sourceAtoms (expanded U))
    (hv : Given FamilyQuestion.restrictedField (Question.graph D V)) (hr : FamilyQuestion.Planar D V) :
    SmoothPlane (expanded U) V D := by
  have h : COne.RegularDomain D V := hr
  have hX : DefMap sourceAtoms univ (D.indicator V) := COne.indicator_definable hv.global.definable
  obtain ⟨m,W,hw,hit⟩ := smooth_layers hX h.extended .full (fun _ => isOpen_univ)
  refine ⟨m,W,fun i => ?_,fun a C hc => hit a C ((plane_mask hr a _).mp hc) (subset_univ _)⟩
  have hs (a) := (hw i).2.2 a
  have hj (a) := plane_view hr a (hs a)
  refine ⟨names (hw i).1,?_,fun a C h => (hj a).once C h,?_⟩
  · intro a
    have ht (x : Plane) (hx : x ∈ fibre (W i) a) : (a,x) ∈ D := by
      by_contra he
      exact ((hs a).live hx).2 (indicator_of_notMem he V)
    exact ⟨(hs a).transfer (fun x hx => indicator_of_mem (ht x hx) V),
      by rintro _ ⟨x,hx,rfl⟩; exact ⟨mem_univ x,ht x hx⟩⟩
  intro B _ _ _ R hR
  exact ⟨names (planar_graph hv.global h (hw i).1 (fun a => (hs a).connected) (hR.definable hL)),
    fun b a u v w => plane_single h.extended b a u v w (hs a).project,
    fun b a u => (hj a).fixed b u,fun b a ho u => (hj a).isolated b u ho⟩

end Speissegger.GlobalSections
