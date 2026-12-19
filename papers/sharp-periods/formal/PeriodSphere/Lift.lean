module

public import PeriodSphere.Cycle
public import PeriodCycles.Travel

@[expose] public section

/-!
# Transporting classes carried by a fixed cycle domain
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Sphere

open SharpLN.LN Set MeasureTheory Boxes Cycles Cycles.Chains Cycles.Transport
open scoped Classical Topology

open CategoryTheory unitInterval

variable {T X Y : Type} [TopologicalSpace T] [TopologicalSpace X] [TopologicalSpace Y]

/-- A continuously parametrized copy of a fixed cycle domain.
The map need not exhaust the complex fibers. -/
structure Lift (B : Bundle T X) (U : Set T) (Y : Type) [TopologicalSpace Y] where
  map : C(↥U × Y,X)
  mem : ∀ t y, map (t,y) ∈ B.locus t.val

namespace Lift

variable {B : Bundle T X} {U : Set T} (P : Lift B U Y) {n : ℕ}

def mapAt (t : U) : C(Y,B.space t.val) :=
  ⟨fun y => ⟨P.map (t,y),P.mem t y⟩,(P.map.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩

def pairAt (t : U) : pair (∅ : Set Y) ⟶ B.fiber t.val :=
  ofMap (P.mapAt t) (fun _ h => h.elim)

def classAt (t : U) (c : H (∅ : Set Y) n) := (singular n).map (P.pairAt t) c

variable {s t : T} (γ : Path s t) (hγ : ∀ i, γ i ∈ U)

def along : C(I × Y,B.along γ) := by
  let p : C(I,U) := ⟨fun i => ⟨γ i,hγ i⟩,γ.continuous.subtype_mk _⟩
  exact ⟨fun z => ⟨(z.1,P.map (p z.1,z.2)),P.mem (p z.1) z.2⟩,
    (continuous_fst.prodMk (P.map.continuous.comp ((p.continuous.comp continuous_fst).prodMk continuous_snd))).subtype_mk _⟩

theorem along_eq (i : I) {v : T} (he : γ i = v) (hv : v ∈ U) (x : Y) :
    P.along γ hγ (i,x) = (P.pairAt ⟨v,hv⟩ ≫ B.includeAt γ i he).hom.right x := by
  subst v
  rfl

include hγ in
theorem transport (hs : s ∈ U) (ht : t ∈ U) (c : H (∅ : Set Y) n) :
    B.Travels γ (singular n) (P.classAt ⟨s,hs⟩ c) (P.classAt ⟨t,ht⟩ c) := by
  have h := relative_homotopy (A := ∅) (B := {z : B.along γ | z.val.2 ∈ B.boundary (γ z.val.1)})
    n (P.along γ hγ) (fun _ _ h => h.elim)
    (P.pairAt ⟨s,hs⟩ ≫ B.includeAt γ 0 γ.source) (P.pairAt ⟨t,ht⟩ ≫ B.includeAt γ 1 γ.target)
    (P.along_eq γ hγ 0 γ.source hs) (P.along_eq γ hγ 1 γ.target ht)
  rw [Functor.map_comp,Functor.map_comp] at h
  exact ConcreteCategory.congr_hom h c

theorem represents (Q : Lift B U (sphere n)) (x : U) :
    Represents {w : B.space x.val | w.val ∈ B.boundary x.val} n
      (mapping (Q.mapAt x) n (chain n)) (Q.classAt x (signedClass n)) :=
  (Sphere.represents n).map (Q.pairAt x)

end Lift
end SharpPeriods.Sphere
