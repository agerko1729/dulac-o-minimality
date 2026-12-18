module

public import GlobalReturn
public import GlobalLayers

@[expose] public section
noncomputable section
open Set DulacOmin
namespace Speissegger.GlobalSections
open Question
open FamilyQuestion (fibre Given Names)
set_option autoImplicit false

open CycleQuestion (Orbit LimitCycle IsolatedFixed sectionImage Detects)
open FamilyQuestion (expanded names)
variable {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {V : A × Space → Space} {n : Space} {W : Set (A × Plane)} {U : Set (ℝ → ℝ)}

theorem polynomial_tests (hL : Interprets sourceAtoms (expanded U))
    (h : SphereCycles.System V univ) (hv : COne.Spherical.ProjectedData V) (hn : n ∈ sphere)
    (hw : Definable sourceAtoms W) (hs : W ⊆ safe V n)
    (ht : ∀ a, Cycles.Section (chartVelocity n (fun z => V (a,z))) (fibre W a)) :
    Detects (expanded U) V sphere sphere (fromChart n) (fun a => chartVelocity n (fun z => V (a,z))) W ∧
    LocalCycles.Tests (expanded U) V sphere sphere (fromChart n) W := by
  have hview := LocalCycles.sphere_view h hn
  have hone (a) (C : Set Space) (hc : Orbit sphere (fun z => V (a,z)) C) :
      (C ∩ sectionImage (fromChart n) W a).Subsingleton := by
    rintro _ ⟨hx,x,hwx,rfl⟩ _ ⟨hy,y,hwy,rfl⟩
    obtain ⟨D,hD,he⟩ := (hview.orbit a).2 C hc (avoids hc hs hwx hx)
    have hm (z : Plane) (hz : fromChart n z ∈ C) : z ∈ D := by
      obtain ⟨v,hv,he⟩ := he.symm ▸ hz
      exact hview.injective he ▸ hv
    exact congrArg _ ((ht a).single (hview.field.regular a) hD ⟨hm x hx,hwx⟩ ⟨hm y hy,hwy⟩)
  have htest : LocalCycles.Tests (expanded U) V sphere sphere (fromChart n) W := by
    intro B _ _ _ R hR
    let G := LocalCycles.graph V sphere sphere (fromChart n) W R
    let G' := LocalCycles.graph V sphere (sphere \ {pole n}) (fromChart n) W R
    have hi (b : B) (a : A) (u : ℝ) : ((b,a),u,u) ∈ G ↔ ((b,a),u,u) ∈ G' := by
      refine ⟨fun h => ?_,fun h => chart_into_whole h⟩
      obtain ⟨x,hx,hu,C,hc,hh,hm⟩ := global_fixed_orbit b a u (ht a).project h
      exact (hview.fixed b a u (ht a)).mpr ⟨x,hx,hu,C,hc,avoids hc hs hx hm,hh,hm⟩
    refine ⟨names (spherical_graph hv hn hw (fun a => (ht a).connected) (hR.definable hL)),
      fun b a u v w => unique_return hv hn b a u v w (ht a).project,?_,?_⟩
    · intro b a u
      change ((b,a),u,u) ∈ G ↔ _
      rw [hi]
      refine (hview.fixed b a u (ht a)).trans ?_
      constructor
      · rintro ⟨x,hx,hu,C,hc,_,hh,hm⟩
        exact ⟨x,hx,hu,C,hc,hc.2,hh,hm⟩
      rintro ⟨x,hx,hu,C,hc,_,hh,hm⟩
      exact ⟨x,hx,hu,C,hc,avoids hc hs hx hm,hh,hm⟩
    intro b a hop u
    have he : IsolatedFixed G (b,a) u ↔ IsolatedFixed G' (b,a) u := by simp only [IsolatedFixed,hi]
    refine he.trans ((hview.isolated b a u (ht a) hop).trans ?_)
    constructor
    · rintro ⟨x,hx,hu,C,hc,_,hh,hm⟩
      exact ⟨x,hx,hu,C,hc,hc.1.2,hh,hm⟩
    rintro ⟨x,hx,hu,C,hc,_,hh,hm⟩
    exact ⟨x,hx,hu,C,hc,avoids hc.1 hs hx hm,hh,hm⟩
  exact ⟨detect hL hw ht hone htest,htest⟩

/-- The full coefficient family of each total degree has finitely many
moving analytic transversals with whole-surface return tests. -/
theorem polynomial (hL : Interprets sourceAtoms (expanded U)) : Polynomial (expanded U) := by
  classical
  intro k
  refine ⟨(LocalCycles.families hL k).1,?_⟩
  let V := CycleQuestion.compactified k
  have h : SphereCycles.System V univ := SphereCycles.poincare_system k
  obtain ⟨F,hF,hh⟩ := h.frames
  have view (n : F) := LocalCycles.sphere_view h (hF n.property)
  have hl (n : F) := layers (view n).field (safe_named h n) (fun a => safe_open h a n)
  choose m W hw hit using hl
  let J := Σ n : F, Fin (m n)
  let e := Fintype.equivFin J
  let frame (j : J) : Space := j.1
  let wall (j : J) := W j.1 j.2
  refine ⟨_,frame ∘ e.symm,wall ∘ e.symm,fun i => ?_,fun a C hc => ?_⟩
  · let j := e.symm i
    have hs := hw j.1 j.2
    have hn := hF j.1.property
    exact ⟨hn,polynomial_tests hL h (SurfaceQuestion.coefficients k) hn hs.1 hs.2.1 hs.2.2⟩
  have hC := CycleQuestion.sphere_orbit.mp hc
  obtain ⟨n,hn,hp⟩ := hh a (mem_univ a) C hC
  let i : F := ⟨n,hn⟩
  obtain ⟨D,hD,he⟩ := ((view i).orbit a).2 C hc (hC.visible hp)
  have hs : D ⊆ fibre (safe V i) a :=
    fun _ hx => safe_cover h hC hp (he ▸ mem_image_of_mem (fromChart i) hx)
  obtain ⟨j,x,hx,hwx⟩ := hit i a D hD hs
  refine ⟨e ⟨i,j⟩,?_⟩
  simp only [Function.comp_apply,e.symm_apply_apply]
  exact ⟨fromChart n x,he ▸ mem_image_of_mem _ hx,x,hwx,rfl⟩

end Speissegger.GlobalSections
