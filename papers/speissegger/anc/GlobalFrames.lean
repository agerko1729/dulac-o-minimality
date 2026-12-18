module

public import GlobalUnique
public import GlobalReturn

@[expose] public section
noncomputable section
open Set DulacOmin
namespace Speissegger.GlobalSections
open Question
open FamilyQuestion (fibre Given Names)
set_option autoImplicit false

open CycleQuestion (Orbit LimitCycle)
open Sphere (Tangent visible chartField paint read)
variable {X : Space → Space} {C : Set Space} {n : Space}

theorem Round.circuit (hc : Round X C) (ht : Tangent X)
    (hr : ∀ n ∈ Question.sphere, COne.Regular (chartField n X)) {x : Space} (hx : x ∈ C) :
    ∃ T η, SphereCycles.Circuit X x η T ∧ η '' Icc 0 T = C := by
  obtain ⟨n,hn,hp⟩ := hc.sphere.thin.miss
  obtain ⟨T,ζ,hz,he⟩ := moving_circuit (hr n hn) (hc.read ht hn hp) (mem_image_of_mem (Sphere.read n) hx)
  have hz' : Cycles.Circuit (chartField n X) univ (Sphere.read n x) ζ T :=
    ⟨⟨hz.seg.lt,hz.seg.deriv,hz.seg.regular,fun t h => ⟨mem_univ _,(hz.seg.inside t h).2⟩⟩,
      mem_univ _,hz.start,hz.stop⟩
  refine ⟨T,paint n ∘ ζ,?_,?_⟩
  · have hh := SphereCycles.paint_circuit ht hn hz'
    rwa [Sphere.paint_read hn (hc.sphere.visible hp hx)] at hh
  rw [image_comp,he,SphereCycles.image_read hn (hc.sphere.visible hp)]

theorem circuit_round {x : Space} {η : ℝ → Space} {T : ℝ} (h : SphereCycles.Circuit X x η T) :
    Round X (η '' Icc 0 T) :=
  ⟨h.orbit.1,image_subset_iff.mpr fun t ht => ⟨h.seg.surface ht,h.seg.regular t ht⟩⟩

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {V : A × Space → Space}

def incidences (V : A × Space → Space) : Set ((A × Space) × Space) :=
  {w | ∃ C, Round (fun z => V (w.1.1,z)) C ∧ w.1.2 ∈ C ∧ w.2 ∈ C}

/-- Use a singleton gate to read every point of a circuit. -/
theorem incidences_named (h : COne.Spherical.ProjectedData V) :
    Definable sourceAtoms (incidences V) := by
  let p := DefMap.var (T := sourceAtoms) (X := (A × Space) × Space)
  let G := {w : (A × Space) × Space | w.2 ∈ sphere ∧ w.2 = w.1.2}
  have hg : Definable sourceAtoms G :=
    (p.snd.test Sphere.globe_definable).inter (Frechet.def_eq p.snd p.fst.snd)
  have hconn (u : A × Space) : IsPreconnected (fibre G u) :=
    (show (fibre G u).Subsingleton from fun _ hx _ hy => hx.2.trans hy.2.symm).isPreconnected
  let V' := fun w : (A × Space) × Space => V (w.1.1,w.2)
  have hp := h.pull (DefMap.var (T := sourceAtoms) (X := A × Space)).fst
  have hm : Definable sourceAtoms (FamilyQuestion.marked V' G Gᶜ sphere) := by
    rw [FamilyQuestion.sphere_graph]
    exact hp.marks hg hg.compl (fun _ hx => hx.1) hconn (fun _ => Set.disjoint_left.mpr fun _ hz => hz)
  convert ((p.fst.pair (p.fst.snd.pair p.fst.snd)).pair p.snd).test hm using 1
  apply Set.ext
  rintro ⟨⟨a,x⟩,y⟩
  constructor
  · rintro ⟨C,hC,hx,hy⟩
    obtain ⟨T,η,hη,he⟩ := hC.circuit (h.tangent a) (projected_regular h a) hx
    exact ⟨⟨(hC.2 hx).1,rfl⟩,⟨(hC.2 hx).1,rfl⟩,T,η,
      ⟨hη.seg.lt,hη.seg.deriv,hη.seg.regular,fun t ht hh => hη.seg.inside t ht hh.2,hη.seg.surface⟩,
      hη.start,hη.stop,he.symm ▸ hy⟩
  rintro ⟨_,_,T,η,⟨hT,hd,hr,hi,hg⟩,h₀,h₁,hy⟩
  have hη : SphereCycles.Circuit (fun z => V (a,z)) x η T :=
    ⟨⟨hT,hd,hr,fun t ht he => hi t ht ⟨hg _ (Ioo_subset_Icc_self ht),he⟩,hg⟩,h₀,h₁⟩
  exact ⟨_,circuit_round hη,⟨0,left_mem_Icc.mpr hT.le,h₀⟩,hy⟩

theorem incidences_eq (h : COne.Spherical.ProjectedData V) {a : A} {x : Space}
    (hc : Round (fun z => V (a,z)) C) (hx : x ∈ C) : fibre (incidences V) (a,x) = C := by
  ext z
  constructor
  · rintro ⟨D,hd,hx',hz⟩
    exact round_unique (h.tangent a) (projected_regular h a) hd hc ⟨x,hx',hx⟩ ▸ hz
  exact fun hz => ⟨C,hc,hx,hz⟩

theorem round_frames (h : COne.Spherical.ProjectedData V) :
    ∃ F : Finset Space, (↑F : Set Space) ⊆ sphere ∧
      ∀ a C, Round (fun z => V (a,z)) C → ∃ n ∈ F, pole n ∉ C := by
  obtain ⟨F,hF,hs⟩ := SphereCycles.finite_frames source_tests (incidences_named h)
  refine ⟨F,hF,fun a C hc => ?_⟩
  obtain ⟨x,hx⟩ := hc.sphere.1.isConnected.nonempty
  have hm := hs (a,x)
  change SphereCycles.Thin (fibre (incidences V) (a,x)) → ∃ n ∈ F, pole n ∉ fibre (incidences V) (a,x) at hm
  rw [incidences_eq h hc hx] at hm
  exact hm hc.sphere.thin

def allowed (V : A × Space → Space) (n : Space) :=
  {w : A × Plane | ((w.1,pole n),paint n w.2) ∉ incidences V}

theorem allowed_named (h : COne.Spherical.ProjectedData V) (n : Space) :
    Definable sourceAtoms (allowed V n) := by
  let p := DefMap.var (T := sourceAtoms) (X := A × Plane)
  exact (((p.fst.pair (DefMap.const (pole n))).pair
    (Sphere.paint_definable (DefMap.const n) p.snd)).test (incidences_named h)).compl

theorem allowed_open (h : COne.Spherical.ProjectedData V) (a : A) (n : Space) :
    IsOpen (fibre (allowed V n) a) := by
  change IsOpen (paint n ⁻¹' (fibre (incidences V) (a,pole n))ᶜ)
  apply IsOpen.preimage (SphereCycles.paint_continuous n)
  by_cases he : (fibre (incidences V) (a,pole n)).Nonempty
  · obtain ⟨_,C,hc,hp,_⟩ := he
    rw [incidences_eq h hc hp]
    exact hc.sphere.1.isCompact.isClosed.isOpen_compl
  rw [not_nonempty_iff_eq_empty.mp he,compl_empty]
  exact isOpen_univ

theorem allowed_covers (h : COne.Spherical.ProjectedData V) (a : A)
    (hc : Round (fun z => V (a,z)) C) (hp : pole n ∉ C) {x : Plane} (hx : paint n x ∈ C) :
    (a,x) ∈ allowed V n := by
  rintro ⟨D,hd,ht,hm⟩
  exact hp (round_unique (h.tangent a) (projected_regular h a) hd hc ⟨_,hm,hx⟩ ▸ ht)

end Speissegger.GlobalSections
