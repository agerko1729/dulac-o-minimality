module

public import OutgoingSmooth
public import Speissegger.Correspondence.SubanalyticCells

/-! # Forward and backward progression for globally subanalytic C¹ families -/

@[expose] public section
noncomputable section
open Set Topology
namespace Speissegger.Strata.Family
open Question
open FamilyQuestion (fibre Given restrictedField)
open DulacOmin
open Hilbert16.Interior.Bridge

variable {A : Type} {m : ℕ} {X : A × Space → Space}
  {W : Fin m → Set (A × Plane)} {g : A → Set Plane → Bool}

def step (X : A × Space → Space) (W : Fin m → Set (A × Plane))
    (g : A → Set Plane → Bool) (a : A) :=
  next (atParam X a) (start (atParam X a) (cells W a) (g a))
    (through (atParam X a) (cells W a) (g a))

/-- Empty fibres used to pad the finite index set cannot carry a passage. -/
theorem step_eq :
    {w : (A × Space) × Space | step X W g w.1.1 w.1.2 w.2} =
      Sphere.familySuccessors X (family fun a => start (atParam X a) (cells W a) (g a))
        (fun i => family (piece X W g false i)) := by
  ext ⟨⟨a,x⟩,y⟩
  constructor
  · rintro ⟨hx,hy,hn,H,hH,hp⟩
    obtain ⟨_,i,hi⟩ := (through_iff a H).mp hH
    exact ⟨hx,hy,hn,H,⟨i,hi⟩,hp⟩
  rintro ⟨hx,hy,hn,H,⟨i,hi⟩,hp⟩
  refine ⟨hx,hy,hn,H,(through_iff a H).mpr ⟨?_,i,hi⟩,hp⟩
  obtain ⟨_,_,_,_,_,_,γ,⟨t,ht⟩,hd,_,_⟩ := hp
  exact ⟨γ t,(hd t ht).2.2.1⟩

theorem smooth (hr : FamilyQuestion.Spherical (univ ×ˢ sphere) X) (a : A) :
    Sphere.SmoothWithin sphere (atParam X a) :=
  Sphere.SmoothWithin.of_charts fun n hn _ hz =>
    (hr.2.1 a n hn).contDiffAt ((hr.1 a n hn).mem_nhds ⟨mem_univ _,hz⟩)

private theorem reversed {v : Space → Space} {H : Set Space} {x y : Space}
    (h : Sphere.Passage v H x y) (hr : Sphere.SmoothWithin sphere v) :
    Sphere.Passage (-v) H y x := by
  obtain ⟨t,γ,h,h₀,h₁⟩ := h.smooth_travel hr h.1 h.2.1
  have hm (s) (hs : s ∈ Icc 0 t) : t-s ∈ Icc 0 t := by constructor <;> linarith [hs.1,hs.2]
  have ht : Sphere.Segment (-v) H (fun s => γ (t-s)) 0 t := by
    refine ⟨h.lt,fun s hs => (h.deriv _ (hm s hs)).comp_const_sub t s,
      fun s hs => neg_ne_zero.mpr (h.regular _ (hm s hs)),?_,fun s hs => h.surface (hm s hs)⟩
    intro s hs
    apply h.inside
    constructor <;> linarith [hs.1,hs.2]
  simpa only [sub_zero,sub_self,h₀,h₁] using ht.travel.passage

def direction (R : Space → Space → Prop) (b : Bool) (x y : Space) : Prop :=
  if b then R y x else R x y

theorem progress_iff (b : Bool) (a : A) (x y : Space) :
    ((a,x),y) ∈ progress X W g b ↔ direction (step X W g a) b x y ∨
      ((¬∃ z, direction (step X W g a) b x z) ∧ y = 0) := by
  cases b <;> rfl

theorem progress_unique (a : A) (hr : Sphere.SmoothWithin sphere (atParam X a))
    (h : Planar (planeField (atParam X a)) (cells W a) (g a)) (b : Bool) (x : Space) :
    ∃! y, ((a,x),y) ∈ progress X W g b := by
  let v := atParam X a
  let T := start v (cells W a) (g a)
  let C := through v (cells W a) (g a)
  have hd {H} (hH : H ∈ C) : H ⊆ sphere := by
    obtain ⟨D,_,rfl⟩ := hH
    exact lift_subset D
  have uniq {u : Space → Space} (hu : Sphere.SmoothWithin sphere u) {y z}
      (hy : next u T C x y) (hz : next u T C x z) : y = z := by
    obtain ⟨_,hy,_,H,hH,k⟩ := hy
    obtain ⟨_,hz,_,J,hJ,l⟩ := hz
    exact Sphere.Passage.smooth_unique k l hu (hd hH) (hd hJ) k.1 k.2.1 l.2.1
      (disjoint_left.mp (avoids h hJ) hy) (disjoint_left.mp (avoids h hH) hz)
  have rev {y} (hy : next v T C y x) : next (-v) T C x y := by
    obtain ⟨hy,hx,hn,H,hH,hp⟩ := hy
    exact ⟨hx,hy,hn.symm,H,hH,reversed hp hr⟩
  simp only [progress_iff]
  by_cases he : ∃ y, direction (step X W g a) b x y
  · obtain ⟨y,hy⟩ := he
    refine ⟨y,.inl hy,fun z hz => ?_⟩
    have hk := hz.resolve_right (fun t => t.1 ⟨y,hy⟩)
    cases b
    · exact uniq hr hk hy
    exact uniq (u := -v) (fun p hp hd => (hr p hp hd).neg) (rev hk) (rev hy)
  exact ⟨0,.inr ⟨he,rfl⟩,fun z hz => (hz.resolve_left (fun k => he ⟨z,k⟩)).2⟩

variable [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]

/-- Use the connected complement of each cell as a return section.
The union of the gates does not have to be connected. -/
theorem step_definable (hx : Given restrictedField (graph (univ ×ˢ sphere) X))
    (hr : FamilyQuestion.Spherical (univ ×ˢ sphere) X)
    (h : Uniform restrictedField (fun p => planeField (atParam X p.1) p.2) W g) :
    Definable sourceAtoms {w : (A × Space) × Space | step X W g w.1.1 w.1.2 w.2} := by
  let D : Set (A × Space) := univ ×ˢ sphere
  let T := family fun a => start (atParam X a) (cells W a) (g a)
  let C := fun i => family (piece X W g false i)
  have hv := Orders.of_given hx
  have ht : Definable sourceAtoms T := (start_named hv h).source interpreted
  have hc (i) : Definable sourceAtoms (C i) :=
    (piece_named (chart_named hv) h false i).source interpreted
  have hs : T ⊆ D := by
    rintro ⟨a,z⟩ hz
    refine ⟨mem_univ _,?_⟩
    rcases gate_spec.mp hz with ⟨rfl,_⟩ | k
    · exact north_mem
    exact lift_subset _ k
  have hc' (i) : C i ⊆ D := fun _ k => ⟨mem_univ _,lift_subset _ k.2.2⟩
  have hd (i) : Disjoint T (C i) := by
    apply disjoint_left.mpr
    rintro ⟨a,z⟩ hz hk
    have hm := (through_iff (X := X) (W := W) (g := g) a _).mpr ⟨⟨z,hk⟩,i,rfl⟩
    exact disjoint_left.mp (avoids (h.2 a) hm) hz hk
  have hreg : COne.Spherical.RegularDomain D X := ⟨hr.1,hr.2.1,hr.2.2⟩
  have he := Sphere.steps_of_returns (D := D) (V := X) (fun a p hp _ => smooth hr a p hp hp)
    ht hd (fun i => COne.Spherical.first_returns hx.global hreg (Sphere.outside_definable (hc i))
      (hc i) (fun _ k => k.1.2) (fun a => by
        rw [Sphere.outside_slice]
        exact Sphere.cell_complement (fun _ k => (hc' i k).2) (piece_shape (h.2 a)))
      (fun _ => disjoint_left.mpr fun _ k l => l.2 k))
  rw [inter_eq_left.mpr hs,show (fun i => C i ∩ D) = C from funext fun i => inter_eq_left.mpr (hc' i)] at he
  rw [step_eq]
  exact he

theorem progress_definable (h : Definable sourceAtoms {w : (A × Space) × Space |
    step X W g w.1.1 w.1.2 w.2}) (b : Bool) : Definable sourceAtoms (progress X W g b) := by
  let R := fun w : (A × Space) × Space => direction (step X W g w.1.1) b w.1.2 w.2
  let p := DefMap.var (T := sourceAtoms) (X := (A × Space) × Space)
  have hd : Definable sourceAtoms {w | R w} := by
    cases b
    · exact h
    exact ((p.fst.fst.pair p.snd).pair p.fst.snd).test h
  have he : progress X W g b = {w | R w} ∪ {w | (¬∃ y, R (w.1,y)) ∧ w.2 = 0} := by
    ext ⟨⟨a,x⟩,y⟩
    exact progress_iff b a x y
  rw [he]
  exact hd.union ((p.fst.test hd.ex.compl).inter (p.snd.test .origin))

theorem joint (U : Set (ℝ → ℝ)) : Joint (FamilyQuestion.expanded U) := by
  intro A _ _ _ X hx hr
  obtain ⟨m,W,g,h,hs⟩ := spherical A X hx
  refine ⟨m,W,g,h,fun a => ⟨hs a,tangent_cover (fun p hp => hr.2.2 a p hp ⟨mem_univ _,hp⟩)
    (h.2 a),outgoing_smooth hx hr h a⟩,
    fun b => ⟨FamilyQuestion.names (progress_definable (step_definable hx hr h) b),?_⟩⟩
  exact fun a x => progress_unique a (smooth hr a) (h.2 a) b x

end Speissegger.Strata.Family
