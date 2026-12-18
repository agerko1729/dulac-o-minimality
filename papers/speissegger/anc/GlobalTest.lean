module

public import GlobalMatch
public import GlobalUnique

@[expose] public section
noncomputable section
open Set DulacOmin
namespace Speissegger.GlobalSections
open Question
open FamilyQuestion (fibre Given Names)
set_option autoImplicit false

open Filter Topology
open CycleQuestion (Orbit LimitCycle IsolatedFixed)
open LocalCycles (OpenOn passage)
variable {A B E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : A × E → E} {D : Set (A × E)} {M : Set E} {φ : Plane → E}
    {Y : Plane → Plane} {a : A} {W : Set (A × Plane)}

/-- Zero extension is exactly closed-trace confinement to the phase domain. -/
theorem graph_unmasked (V : A × E → E) (D : Set (A × E)) (M : Set E)
    (φ : Plane → E) (W : Set (A × Plane)) (R : Set ((B × A) × E)) :
    LocalCycles.graph (D.indicator V) M M φ W R =
      LocalCycles.graph V M M φ W {w ∈ R | (w.1.2,w.2) ∈ D} := by
  ext ⟨⟨b,a⟩,u,v⟩
  constructor
  · rintro ⟨x,y,hx,hy,hu,hv,T,η,⟨hT,hd,hr,hi,hm⟩,h₀,h₁,hR⟩
    have hp (t : ℝ) (ht : t ∈ Icc 0 T) : (a,η t) ∈ D := by
      by_contra h
      exact hr t ht (indicator_of_notMem h V)
    refine ⟨x,y,hx,hy,hu,hv,T,η,⟨hT,?_,?_,hi,hm⟩,h₀,h₁,fun _ ht => ⟨hR ht,hp _ ht⟩⟩
    · intro t ht
      change HasDerivAt η (V (a,η t)) t
      rw [← indicator_of_mem (hp t ht) V]
      exact hd t ht
    intro t ht
    change V (a,η t) ≠ 0
    rw [← indicator_of_mem (hp t ht) V]
    exact hr t ht
  rintro ⟨x,y,hx,hy,hu,hv,T,η,⟨hT,hd,hr,hi,hm⟩,h₀,h₁,hR⟩
  have hp (t : ℝ) (ht : t ∈ Icc 0 T) : (a,η t) ∈ D := (hR ht).2
  refine ⟨x,y,hx,hy,hu,hv,T,η,⟨hT,?_,?_,hi,hm⟩,h₀,h₁,fun _ ht => (hR ht).1⟩
  · intro t ht
    change HasDerivAt η (D.indicator V (a,η t)) t
    rw [indicator_of_mem (hp t ht) V]
    exact hd t ht
  intro t ht
  change D.indicator V (a,η t) ≠ 0
  rw [indicator_of_mem (hp t ht) V]
  exact hr t ht

structure View (V : A × E → E) (D : Set (A × E)) (M : Set E)
    (φ : Plane → E) (Y : Plane → Plane) (a : A) (W : Set (A × Plane)) : Prop where
  continuous : Continuous φ
  injective : Function.Injective φ
  regular : COne.Regular Y
  trans : Transversal Y (fibre W a)
  mask : ∀ C, Orbit (M ∩ fibre D a) (fun z => V (a,z)) C ↔
    Orbit (live M (fun z => D.indicator V (a,z))) (fun z => D.indicator V (a,z)) C
  paint : ∀ C, Moving Y C → Orbit (M ∩ fibre D a) (fun z => V (a,z)) (φ '' C)
  read : ∀ C, Orbit (M ∩ fibre D a) (fun z => V (a,z)) C →
    (C ∩ φ '' fibre W a).Nonempty → ∃ C', Moving Y C' ∧ φ '' C' = C
  limit : ∀ C, Moving Y C → (LimitCycle (Live Y) Y C ↔ LimitCycle (M ∩ fibre D a) (fun z => V (a,z)) (φ '' C))
  travel : ∀ H x, LocalCycles.stays Y (fibre W a) (φ ⁻¹' H) x x →
    passage (fun z => D.indicator V (a,z)) M M φ (fibre W a) H x x

namespace View
variable (h : View V D M φ Y a W) {R : Set ((B × A) × E)}
include h

theorem once (C) (hc : Orbit (M ∩ fibre D a) (fun z => V (a,z)) C) :
    (C ∩ φ '' fibre W a).Subsingleton := by
  rintro _ ⟨hx,x,hwx,rfl⟩ _ ⟨hy,y,hwy,rfl⟩
  obtain ⟨D,hD,he⟩ := h.read C hc ⟨_,hx,x,hwx,rfl⟩
  have hm (z : Plane) (hz : φ z ∈ C) : z ∈ D := by
    obtain ⟨v,hv,he⟩ := he.symm ▸ hz
    exact h.injective he ▸ hv
  exact congrArg _ (h.trans.single h.regular hD ⟨hm x hx,hwx⟩ ⟨hm y hy,hwy⟩)

theorem marks (b : B) (u : ℝ) :
    ((b,a),u,u) ∈ LocalCycles.graph (D.indicator V) M M φ W R ↔
      mark Y (fibre W a) (φ ⁻¹' fibre R (b,a)) u := by
  constructor
  · rintro ⟨x,y,hx,hy,he,hf,T,η,⟨hT,hd,hr,_,hm⟩,h₀,h₁,hh⟩
    have hxy : y = x := h.trans.project hy hx (hf.trans he.symm)
    subst y
    let C := η '' Ico 0 T
    have hx' : φ x ∈ C := ⟨0,left_mem_Ico.mpr hT,h₀⟩
    have hhper : Dulac.IsPeriodicOrbit (fun z => D.indicator V (a,z)) (η '' Ico 0 T) :=
      Dulac.periodicOrbit_of_closed hT (h₁.trans h₀.symm) hd (hr 0 (left_mem_Icc.mpr hT.le))
    have hc : Orbit (M ∩ fibre D a) (fun z => V (a,z)) C := (h.mask C).mpr
      ⟨hhper,
        image_subset_iff.mpr fun _ hs => ⟨hm _ (Ico_subset_Icc_self hs),hr _ (Ico_subset_Icc_self hs)⟩⟩
    obtain ⟨C',hc',he'⟩ := h.read C hc ⟨_,hx',x,hx,rfl⟩
    obtain ⟨p,hp,heq⟩ := he'.symm ▸ hx'
    refine ⟨x,hx,he,C',hc',image_subset_iff.mp ?_,h.injective heq ▸ hp⟩
    rw [he']
    exact (image_mono Ico_subset_Icc_self).trans hh.image_subset
  rintro ⟨x,hx,he,C,hc,hs,hm⟩
  exact ⟨x,x,hx,hx,he,he,h.travel _ _ (return_of_moving h.regular h.trans hx hc hs hm)⟩

theorem fixed (b : B) (u : ℝ) :
    ((b,a),u,u) ∈ LocalCycles.graph (D.indicator V) M M φ W R ↔
    ∃ x, (a,x) ∈ W ∧ x.1 = u ∧
      ∃ C, Orbit (M ∩ fibre D a) (fun z => V (a,z)) C ∧ C ⊆ fibre R (b,a) ∧ φ x ∈ C := by
  rw [h.marks]
  constructor
  · rintro ⟨x,hx,he,C,hc,hh,hm⟩
    exact ⟨x,hx,he,_,h.paint C hc,image_subset_iff.mpr hh,mem_image_of_mem _ hm⟩
  rintro ⟨x,hx,he,C,hc,hh,hm⟩
  obtain ⟨C',hc',rfl⟩ := h.read C hc ⟨_,hm,x,hx,rfl⟩
  obtain ⟨y,hy,hy'⟩ := hm
  exact ⟨x,hx,he,C',hc',image_subset_iff.mp hh,h.injective hy' ▸ hy⟩

theorem isolated (b : B) (u : ℝ) (ho : OpenOn (M ∩ fibre D a) (fibre R (b,a))) :
    IsolatedFixed (LocalCycles.graph (D.indicator V) M M φ W R) (b,a) u ↔
    ∃ x, (a,x) ∈ W ∧ x.1 = u ∧
      ∃ C, LimitCycle (M ∩ fibre D a) (fun z => V (a,z)) C ∧ C ⊆ fibre R (b,a) ∧ φ x ∈ C := by
  obtain ⟨U,hU,he⟩ := ho
  have hm (C) (hc : Moving Y C) : C ⊆ φ ⁻¹' fibre R (b,a) ↔ C ⊆ φ ⁻¹' U := by
    have hp (x : Plane) (hx : x ∈ C) := (h.paint C hc).2 (mem_image_of_mem φ hx)
    exact ⟨fun hh x hx => (he ▸ (show φ x ∈ (M ∩ fibre D a) ∩ fibre R (b,a) from ⟨hp x hx,hh hx⟩)).2,
      fun hh x hx => (he.symm ▸ (show φ x ∈ (M ∩ fibre D a) ∩ U from ⟨hp x hx,hh hx⟩)).2⟩
  have hi (v) : ((b,a),v,v) ∈ LocalCycles.graph (D.indicator V) M M φ W R ↔
      mark Y (fibre W a) (φ ⁻¹' U) v := by
    rw [h.marks]
    exact exists_congr fun _ => and_congr_right fun _ => and_congr_right fun _ =>
      exists_congr fun C => and_congr_right fun hc => and_congr (hm C hc) Iff.rfl
  simp only [IsolatedFixed,hi]
  rw [isolated_mark h.regular h.trans (hU.preimage h.continuous)]
  constructor
  · rintro ⟨x,hx,he',C,hc,hh,hx'⟩
    exact ⟨x,hx,he',_,(h.limit C hc.1).mp hc,image_subset_iff.mpr ((hm _ hc.1).mpr hh),mem_image_of_mem _ hx'⟩
  rintro ⟨x,hx,he',C,hc,hh,hx'⟩
  obtain ⟨C',hc',rfl⟩ := h.read C hc.1 ⟨_,hx',x,hx,rfl⟩
  obtain ⟨y,hy,hy'⟩ := hx'
  exact ⟨x,hx,he',C',(h.limit C' hc').mpr hc,(hm _ hc').mp (image_subset_iff.mp hh),h.injective hy' ▸ hy⟩
end View

end Speissegger.GlobalSections
