module

public import GlobalOrbit
public import Speissegger.SphereCycles.Orbits
public import Speissegger.COne.SphereDomain
public import Speissegger.COne.Domain

@[expose] public section
noncomputable section
open Set DulacOmin
namespace Speissegger.GlobalSections
open Question
open FamilyQuestion (fibre Given Names)
set_option autoImplicit false

open Filter Topology
open CycleQuestion (Orbit Periodic)
abbrev Round (X : Space → Space) := Orbit (live sphere X) X

variable {A E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {a : A}
variable {X : Space → Space} {C C' : Set Space} {n : Space}

theorem Round.sphere (hc : Round X C) : SphereCycles.Orbit X C :=
  ⟨hc.1,fun _ h => (hc.2 h).1⟩

theorem Round.read (hc : Round X C) (ht : Sphere.Tangent X) (hn : n ∈ Question.sphere)
    (hp : pole n ∉ C) : Moving (Sphere.chartField n X) (Sphere.read n '' C) := by
  refine ⟨hc.sphere.read hn hp,?_⟩
  rintro _ ⟨z,hz,rfl⟩
  refine ⟨mem_univ _,?_⟩
  rw [Sphere.chart_regular ht hn,Sphere.paint_read hn (hc.sphere.visible hp hz)]
  exact (hc.2 hz).2

theorem round_paint (ht : Sphere.Tangent X) (hn : n ∈ sphere) {D : Set Plane}
    (hd : Moving (Sphere.chartField n X) D) : Round X (Sphere.paint n '' D) := by
  refine ⟨(SphereCycles.paint_orbit ht hn hd.1).1,?_⟩
  rintro _ ⟨z,hz,rfl⟩
  exact ⟨(Sphere.paint_visible hn _).1,(Sphere.chart_regular ht hn _).mp (hd.2 hz).2⟩

theorem round_unique (ht : Sphere.Tangent X) (hr : ∀ n ∈ sphere, COne.Regular (Sphere.chartField n X))
    (hc : Round X C) (hd : Round X C') (hm : (C ∩ C').Nonempty) : C = C' := by
  obtain ⟨n,hn,hp⟩ := (hc.sphere.thin.union hc.sphere.1.isCompact.isClosed hd.sphere.thin).miss
  have hp₁ : pole n ∉ C := fun h => hp (.inl h)
  have hp₂ : pole n ∉ C' := fun h => hp (.inr h)
  obtain ⟨z,hz,hz'⟩ := hm
  have he := moving_unique (hr n hn) (hc.read ht hn hp₁) (hd.read ht hn hp₂)
    ⟨_,mem_image_of_mem _ hz,mem_image_of_mem _ hz'⟩
  rw [← SphereCycles.image_read hn (hc.sphere.visible hp₁),← SphereCycles.image_read hn (hd.sphere.visible hp₂),he]

theorem mask {D : Set (A × E)} {V : A × E → E} {M : Set E}
    (h : ∀ C, Orbit (M ∩ fibre D a) (fun z => V (a,z)) C → ∀ z ∈ C, V (a,z) ≠ 0)
    (C : Set E) :
    Orbit (M ∩ fibre D a) (fun z => V (a,z)) C ↔
      Orbit (live M (fun z => D.indicator V (a,z))) (fun z => D.indicator V (a,z)) C := by
  constructor
  · intro hc
    have he : EqOn (fun z => D.indicator V (a,z)) (fun z => V (a,z)) C :=
      fun z hz => indicator_of_mem (show (a,z) ∈ D from (hc.2 hz).2) V
    exact ⟨periodic_transfer hc.1 he.symm,fun z hz => ⟨(hc.2 hz).1,(he hz).trans_ne (h C hc z hz)⟩⟩
  intro hc
  have hm : C ⊆ M ∩ fibre D a :=
    fun z hz => ⟨(hc.2 hz).1,by by_contra hh; exact (hc.2 hz).2 (indicator_of_notMem (show (a,z) ∉ D from hh) V)⟩
  exact ⟨periodic_transfer hc.1 (fun z h => indicator_of_mem (show (a,z) ∈ D from (hm h).2) V),hm⟩

theorem plane_mask {V : A × Plane → Plane} {D : Set (A × Plane)} (hr : FamilyQuestion.Planar D V)
    (a : A) (C : Set Plane) :
    Orbit (univ ∩ fibre D a) (fun z => V (a,z)) C ↔ Moving (fun z => D.indicator V (a,z)) C := by
  apply mask (C := C)
  intro C hc z hz
  exact periodic_nonzero hc.1 (fun _ hx => (hr a).2.contDiffAt ((hr a).1.mem_nhds (hc.2 hx).2)) hz

theorem plane_unique {V : A × Plane → Plane} {D : Set (A × Plane)} (hr : FamilyQuestion.Planar D V)
    {C E : Set Plane} (hc : Orbit (univ ∩ fibre D a) (fun z => V (a,z)) C)
    (he : Orbit (univ ∩ fibre D a) (fun z => V (a,z)) E) (h : (C ∩ E).Nonempty) : C = E :=
  moving_unique (COne.RegularDomain.extended hr a) ((plane_mask hr a _).mp hc) ((plane_mask hr a _).mp he) h

theorem sphere_mask {V : A × Space → Space} {D : Set (A × Space)} (hr : FamilyQuestion.Spherical D V)
    (a : A) (C : Set Space) :
    Orbit (sphere ∩ fibre D a) (fun z => V (a,z)) C ↔ Round (fun z => D.indicator V (a,z)) C := by
  apply mask (C := C)
  intro C hc z hz
  have h : COne.Spherical.RegularDomain D V := ⟨hr.1,hr.2.1,hr.2.2⟩
  have ho : SphereCycles.Orbit (fun z => V (a,z)) C := ⟨hc.1,hc.2.trans inter_subset_left⟩
  obtain ⟨n,hn,hp⟩ := ho.thin.miss
  have hm (y : Plane) (hy : y ∈ Sphere.read n '' C) : (a,Sphere.paint n y) ∈ D := by
    obtain ⟨q,hq,rfl⟩ := hy
    rw [Sphere.paint_read hn (ho.visible hp hq)]
    exact (hc.2 hq).2
  have hr' := periodic_nonzero (ho.read hn hp) (fun y hy => h.chart a hn (hm y hy)) (mem_image_of_mem _ hz)
  intro he
  apply hr'
  simp [Sphere.chartField,Sphere.paint_read hn (ho.visible hp hz),he,Sphere.reflect,Sphere.dot,Sphere.velocity]

theorem sphere_unique {V : A × Space → Space} {D : Set (A × Space)} (hr : FamilyQuestion.Spherical D V)
    {C E : Set Space} (hc : Orbit (sphere ∩ fibre D a) (fun z => V (a,z)) C)
    (he : Orbit (sphere ∩ fibre D a) (fun z => V (a,z)) E) (hm : (C ∩ E).Nonempty) : C = E := by
  have h : COne.Spherical.RegularDomain D V := ⟨hr.1,hr.2.1,hr.2.2⟩
  exact round_unique (h.extended_tangent a) (fun _ hn => h.extended a hn)
    ((sphere_mask hr a _).mp hc) ((sphere_mask hr a _).mp he) hm

end Speissegger.GlobalSections
