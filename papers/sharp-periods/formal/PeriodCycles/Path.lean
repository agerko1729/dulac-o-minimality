module

public import PeriodCycles.Homology
public import Mathlib.Topology.Path

@[expose] public section

/-!
# Flat classes in a trivialized relative family

Endpoint classes are compared in the relative homology of the
pullback along the path. Mapping that pair to the model
identifies their coordinates. The argument is purely functorial.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Cycles

open Set CategoryTheory unitInterval

namespace Transport

variable {T X : Type} [TopologicalSpace T] [TopologicalSpace X]

/-- A pair over each base point, with its induced topology. -/
structure Bundle (T X : Type) where
  locus : T → Set X
  boundary : T → Set X

namespace Bundle

variable (B : Bundle T X)

abbrev space (t : T) := ↥(B.locus t)

abbrev fiber (t : T) := pair {x : B.space t | x.val ∈ B.boundary t}

abbrev total (U : Set T) := {z : T × X // z.1 ∈ U ∧ z.2 ∈ B.locus z.1}

variable {s t : T} (γ : Path s t)

abbrev along := {z : I × X // z.2 ∈ B.locus (γ z.1)}

abbrev pull := pair {z : B.along γ | z.val.2 ∈ B.boundary (γ z.val.1)}

def includeAt (i : I) {u : T} (he : γ i = u) : B.fiber u ⟶ B.pull γ := by
  let f : C(B.space u,B.along γ) :=
    ⟨fun x => ⟨(i,x.val), (congrArg (fun v => x.val ∈ B.locus v) he).mpr x.property⟩,
      (continuous_const.prodMk continuous_subtype_val).subtype_mk _⟩
  exact ofMap f (fun x hx => (congrArg (fun v => x.val ∈ B.boundary v) he).mpr hx)

/-- An equality of endpoint classes in the pullback pair. For
relative singular homology this is the transport relation under
any trivialization along the path. -/
def Travels (H : TopPair.{0} ⥤ ModuleCat.{0} ℂ) (a : H.obj (B.fiber s)) (b : H.obj (B.fiber t)) : Prop :=
  H.map (B.includeAt γ 0 γ.source) a = H.map (B.includeAt γ 1 γ.target) b

end Bundle

/-- The part of a product trivialization needed for identifying
the coordinates of a transported class. -/
structure Product (B : Bundle T X) (U : Set T) where
  Model : Type
  [topology : TopologicalSpace Model]
  relative : Set Model
  iso : ∀ (t : T), t ∈ U → Model ≃ₜ B.space t
  preserves : ∀ t ht x, x ∈ relative ↔ (iso t ht x).val ∈ B.boundary t
  projection : C(B.total U,Model)
  inverse : ∀ t ht (x : B.space t), projection ⟨(t,x.val),ht,x.property⟩ = (iso t ht).symm x

attribute [instance] Product.topology

namespace Product

variable {B : Bundle T X} {U : Set T} (P : Product B U)

abbrev model := pair P.relative

def pairIso (t : T) (ht : t ∈ U) : P.model ≅ B.fiber t :=
  ofHomeomorph (P.iso t ht) (P.preserves t ht)

theorem projection_relative (y : B.total U) (h : y.val.2 ∈ B.boundary y.val.1) :
    P.projection y ∈ P.relative := by
  rcases y with ⟨⟨t,x⟩,ht,hx⟩
  rw [P.inverse t ht ⟨x,hx⟩,P.preserves t ht,(P.iso t ht).apply_symm_apply]
  exact h

variable {s t : T} (γ : Path s t) (hγ : ∀ i, γ i ∈ U)

def alongMap : B.pull γ ⟶ P.model := by
  let f : C(B.along γ, B.total U) :=
    ⟨fun z => ⟨(γ z.val.1,z.val.2),hγ _,z.property⟩,
      ((γ.continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
        (continuous_snd.comp continuous_subtype_val)).subtype_mk _⟩
  exact ofMap (P.projection.comp f) (fun z hz => P.projection_relative (f z) hz)

theorem includeAt_comp (i : I) {u : T} (he : γ i = u) (hu : u ∈ U) :
    B.includeAt γ i he ≫ P.alongMap γ hγ = (P.pairIso u hu).inv := by
  subst u
  apply pair_ext
  ext x
  exact P.inverse (γ i) hu x

variable {H : TopPair.{0} ⥤ ModuleCat.{0} ℂ}
  {a : H.obj (B.fiber s)} {b : H.obj (B.fiber t)}

include hγ

theorem coordinates (hs : s ∈ U) (ht : t ∈ U) (h : B.Travels γ H a b) :
    H.map (P.pairIso s hs).inv a = H.map (P.pairIso t ht).inv b := by
  rw [← P.includeAt_comp γ hγ 0 γ.source hs,← P.includeAt_comp γ hγ 1 γ.target ht,
    Functor.map_comp,Functor.map_comp]
  exact congrArg (H.map (P.alongMap γ hγ)) h

theorem endpoint (hs : s ∈ U) (ht : t ∈ U) (h : B.Travels γ H a b) :
    b = H.map (P.pairIso t ht).hom (H.map (P.pairIso s hs).inv a) := by
  rw [P.coordinates γ hγ hs ht h]
  exact ((H.mapIso (P.pairIso t ht)).inv_hom_id_apply b).symm

end Product

end Transport

end SharpPeriods.Cycles
