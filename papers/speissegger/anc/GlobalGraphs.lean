module

public import GlobalQuestion
public import Speissegger.SurfaceAnswer
public import Speissegger.COne.Pullback
public import Speissegger.COne.SphereUnique

@[expose] public section
noncomputable section
open Set DulacOmin
namespace Speissegger.GlobalSections
open Question
open FamilyQuestion (fibre Given Names)
set_option autoImplicit false

open FamilyQuestion (Segment ends marked)
open CycleQuestion (sectionImage)
open LocalCycles (passage)

variable {A B E : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {V : A × E → E} {M : Set E} {φ : Plane → E} {W : Set (A × Plane)}
  {R : Set ((B × A) × E)}

def gate (φ : Plane → E) (W : Set (A × Plane)) : Set ((B × A) × E) :=
  {w | w.2 ∈ sectionImage φ W w.1.2}

theorem gate_named (hf : DefMap sourceAtoms univ φ) (hw : Definable sourceAtoms W) :
    Definable sourceAtoms (gate (B := B) φ W) := by
  let x := DefMap.var (T := sourceAtoms) (X := ((B × A) × E) × Plane)
  exact (((x.fst.fst.snd.pair x.snd).test hw).inter
    (Frechet.def_eq (x.snd.map hf) x.fst.snd)).ex

/-- Pull the endpoint relation back to the scalar section and impose the
allowed-set test on the two ends. The interior test also avoids the gate. -/
theorem graph_named (hf : DefMap sourceAtoms univ φ) (hw : Definable sourceAtoms W)
    (hr : Definable sourceAtoms R)
    (he : Definable sourceAtoms (ends (fun w : (B × A) × E => V (w.1.2,w.2))
      (gate φ W) (R \ gate φ W) M)) :
    Definable sourceAtoms (LocalCycles.graph V M M φ W R) := by
  let p := DefMap.var (T := sourceAtoms) (X := (((B × A) × ℝ × ℝ) × Plane) × Plane)
  let a := p.fst.fst.fst
  let x := p.fst.snd
  let y := p.snd
  have hx := (a.snd.pair x).test hw
  have hy := (a.snd.pair y).test hw
  have hu := Frechet.def_eq x.fst p.fst.fst.snd.fst
  have hv := Frechet.def_eq y.fst p.fst.fst.snd.snd
  have hz := (a.pair ((x.map hf).pair (y.map hf))).test he
  have hs := (a.pair (x.map hf)).test hr
  have ht := (a.pair (y.map hf)).test hr
  convert (hx.inter (hy.inter (hu.inter (hv.inter (hz.inter (hs.inter ht)))))).ex.ex using 1
  apply Set.ext
  rintro ⟨⟨b,c⟩,u,v⟩
  constructor
  · rintro ⟨x,y,hx,hy,hu,hv,T,η,⟨hT,hd,hn,hi,hm⟩,h₀,h₁,hH⟩
    have hstart : φ x ∈ fibre R (b,c) := h₀ ▸ hH (left_mem_Icc.mpr hT.le)
    have hstop : φ y ∈ fibre R (b,c) := h₁ ▸ hH (right_mem_Icc.mpr hT.le)
    refine ⟨x,y,hx,hy,hu,hv,?_,hstart,hstop⟩
    exact ⟨η 0,⟨x,hx,rfl⟩,⟨y,hy,rfl⟩,T,η,
      ⟨hT,hd,hn,fun t h => ⟨hH (Ioo_subset_Icc_self h),(hi t h).2⟩,hm⟩,
      h₀,h₁,mem_image_of_mem _ (left_mem_Icc.mpr hT.le)⟩
  rintro ⟨x,y,hx,hy,hu,hv,⟨_,_,_,T,η,⟨hT,hd,hn,hi,hm⟩,h₀,h₁,_⟩,hs,ht⟩
  refine ⟨x,y,hx,hy,hu,hv,T,η,⟨hT,hd,hn,fun t h => ⟨hm t (Ioo_subset_Icc_self h),(hi t h).2⟩,hm⟩,h₀,h₁,?_⟩
  rintro t ⟨hl,hu⟩
  rcases hl.eq_or_lt with rfl | hl
  · rw [h₀]; exact hs
  rcases hu.eq_or_lt with rfl | hu
  · rw [h₁]; exact ht
  exact (hi t ⟨hl,hu⟩).1

theorem spherical_graph {V : A × Space → Space} {n : Space} {R : Set ((B × A) × Space)}
    (h : COne.Spherical.ProjectedData V) (hn : n ∈ sphere)
    (hw : Definable sourceAtoms W) (hc : ∀ a, IsPreconnected (fibre W a)) (hr : Definable sourceAtoms R) :
    Definable sourceAtoms (LocalCycles.graph V sphere sphere (fromChart n) W R) := by
  have hf : DefMap sourceAtoms univ (fromChart n) := Sphere.paint_definable (DefMap.const n) DefMap.var
  let G := gate (B := B) (fromChart n) W
  have hg : Definable sourceAtoms G := gate_named hf hw
  have hm : ∀ w ∈ G, w.2 ∈ sphere := by
    rintro w ⟨x,_,he⟩
    rw [← he]
    exact (Sphere.paint_visible hn _).1
  have hj : ∀ ba, IsPreconnected (fibre G ba) :=
    fun ba => (hc ba.2).image _ (SphereCycles.paint_continuous n).continuousOn
  have hp := h.pull (DefMap.var (T := sourceAtoms) (X := B × A)).snd
  have he : Definable sourceAtoms (marked (fun w : (B × A) × Space => V (w.1.2,w.2))
      G (R \ G) sphere) := by
    rw [FamilyQuestion.sphere_graph]
    exact hp.marks hg (hr.inter hg.compl) hm hj (fun _ => Set.disjoint_left.mpr fun _ ht => ht.2)
  exact graph_named hf hw hr he.ex

end Speissegger.GlobalSections
