module

public import GlobalRound
public import GlobalPlane

@[expose] public section
noncomputable section
open Set DulacOmin
namespace Speissegger.GlobalSections
open Question
open FamilyQuestion (fibre Given Names)
set_option autoImplicit false

open FamilyQuestion (expanded)
variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {V : A × Space → Space} {D : Set (A × Space)} {U : Set (ℝ → ℝ)}

theorem chart_named (hp : COne.Spherical.ProjectedData V) (n : Space) (hn : n ∈ sphere) :
    DefMap sourceAtoms univ (SphereCycles.single n V) := by
  let p := DefMap.var (T := sourceAtoms) (X := A × Plane)
  convert ((p.fst.pair (DefMap.const n)).pair p.snd).map hp.defined using 1
  funext w
  exact (congrFun (SphereCycles.System.eq (V := V) (mem_univ w.1) hn) w.2).symm

theorem smooth_sphere (hL : Interprets sourceAtoms (expanded U))
    (hv : Given FamilyQuestion.restrictedField (Question.graph D V)) (hr : FamilyQuestion.Spherical D V) :
    SmoothSphere (expanded U) V D := by
  classical
  let X := D.indicator V
  have hp : COne.Spherical.ProjectedData X :=
    COne.Spherical.projected_data Subanalytic.Phase.coverage hv.global ⟨hr.1,hr.2.1,hr.2.2⟩
  obtain ⟨F,hF,hm⟩ := round_frames hp
  have hl (n : F) := smooth_layers (chart_named hp n (hF n.property))
    (fun a => projected_regular hp a n (hF n.property)) (allowed_named hp n) (fun a => allowed_open hp a n)
  choose m W hw hit using hl
  let J := Σ n : F, Fin (m n)
  let e := Fintype.equivFin J
  let frame (j : J) : Space := j.1
  let wall (j : J) := W j.1 j.2
  refine ⟨_,frame ∘ e.symm,wall ∘ e.symm,fun i => ?_,fun a C hc => ?_⟩
  · let j := e.symm i
    have hs := hw j.1 j.2
    have hn := hF j.1.property
    exact ⟨hn,sphere_report hL hr hp hn hs.1 hs.2.1 hs.2.2⟩
  have hc' := (sphere_mask hr a C).mp hc
  obtain ⟨n,hn,hh⟩ := hm a C hc'
  let i : F := ⟨n,hn⟩
  let C' := Sphere.read n '' C
  have he : Sphere.paint n '' C' = C := SphereCycles.image_read (hF hn) (hc'.sphere.visible hh)
  have hs : C' ⊆ fibre (allowed X i) a :=
    fun _ hx => allowed_covers hp a hc' hh (he ▸ mem_image_of_mem (Sphere.paint n) hx)
  obtain ⟨j,x,hx,hwx⟩ := hit i a C' (hc'.read (hp.tangent a) (hF hn) hh) hs
  refine ⟨e ⟨i,j⟩,?_⟩
  simp only [Function.comp_apply,e.symm_apply_apply]
  exact ⟨fromChart n x,he ▸ mem_image_of_mem _ hx,x,hwx,rfl⟩

/-- The section families are chosen before the region for a return test.
No chart restriction is imposed on the tested orbit segments. -/
theorem families (hL : Interprets sourceAtoms (expanded U)) : Families (expanded U) := by
  intro A _ _ _
  exact ⟨fun _ _ hv hr => smooth_plane hL hv hr,fun _ _ hv hr => smooth_sphere hL hv hr⟩

end Speissegger.GlobalSections
