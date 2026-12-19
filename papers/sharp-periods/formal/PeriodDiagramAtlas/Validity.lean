module

public import PeriodDiagramAtlas.Feasible
public import PeriodDiagram.Cover
public import PeriodDiagram.Represent

@[expose] public section

/-!
# From real graph descriptions to diagrams

A slot is admissible for the arrows if the
given relations are precisely graphs of
continuous maps on the given loci. The
unused fibers are taken to be empty.
-/

noncomputable section

set_option autoImplicit false

open SharpLN.LN Set SharpPeriods.Boxes MeasureTheory
open SharpPeriods.Volumes hiding Fits
open SharpPeriods.Cycles SharpPeriods.Cycles.Size SharpPeriods.Triangulating

namespace SharpPeriods.Diagram.Charted

variable {G : Shape} {a k N j : ℕ}

structure Scheme (G : Shape) (a : ℕ) where
  dim : G.Node → ℕ
  locus : ∀ i, Set (RealSpace (a+dim i))
  arrow : ∀ i j, G.Edge i j → Set (RealSpace (a+(dim j+dim i)))

namespace Scheme

variable (A : Scheme G a) (t : RealSpace a)

def space (i : G.Node) := Diagram.locus (A.locus i) t

def edges (i j : G.Node) (e : G.Edge i j) := Diagram.locus (A.arrow i j e) t

def Possible := ∀ i j e, Feasible (A.space t j) (A.space t i) (A.edges t i j e)

def mask (i : G.Node) (u : RealSpace a) := {x ∈ A.space u i | A.Possible u}

def drop (i : G.Node) : C(↥(A.mask i t),↥(A.space t i)) :=
  ⟨fun x => ⟨x.val,x.2.1⟩,continuous_subtype_val.subtype_mk _⟩

def insert (ht : A.Possible t) (i : G.Node) : C(↥(A.space t i),↥(A.mask i t)) :=
  ⟨fun x => ⟨x.val,x.2,ht⟩,continuous_subtype_val.subtype_mk _⟩

def homeo (ht : A.Possible t) (i : G.Node) : ↥(A.space t i) ≃ₜ ↥(A.mask i t) where
  toFun := A.insert t ht i
  invFun := A.drop t i
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (A.insert t ht i).continuous
  continuous_invFun := (A.drop t i).continuous

def map (i j : G.Node) (e : G.Edge i j) : C(↥(A.mask j t),↥(A.mask i t)) where
  toFun x := A.insert t x.2.2 i ((x.2.2 i j e).map (A.drop t j x))
  continuous_toFun := continuous_iff_continuousAt.mpr (fun x => ((A.insert t x.2.2 i).continuous.comp
    ((x.2.2 i j e).map.continuous.comp (A.drop t j).continuous)).continuousAt)

def bundle : Diagram.Bundle G (RealSpace a) where
  X i := TopCat.of (RealSpace (A.dim i))
  locus := A.mask
  map i j e u := A.map u i j e

abbrev coords : Coordinates A.bundle := ⟨A.dim,fun i => standard (A.dim i)⟩

def valid := {u | A.Possible u ∧ (A.bundle.fiber u).Cancel}

theorem reads (ht : A.Possible t) (i j : G.Node) (e : G.Edge i j) (z : RealSpace (A.dim j + A.dim i)) :
    Fin.append t z ∈ A.arrow i j e ↔ Fin.append t z ∈ A.coords.arrows i j e := by
  rw [Coordinates.arrow_iff]
  change z ∈ A.edges t i j e ↔ _
  rw [(ht i j e).displays z]
  constructor
  · rintro ⟨x,hx⟩
    exact ⟨A.insert t ht j x,join_iff.mp hx⟩
  · rintro ⟨x,hx⟩
    exact ⟨A.drop t j x,join_iff.mpr hx⟩

def system (ht : A.Possible t) : System G where
  X i := TopCat.of (A.space t i)
  map i j e := (ht i j e).map

def restore (ht : A.Possible t) : (A.bundle.fiber t).Morphism (A.system t ht) where
  map := A.drop t
  comm _ _ _ := rfl

def restrict (ht : A.Possible t) : (A.system t ht).Morphism (A.bundle.fiber t) where
  map := A.insert t ht
  comm _ _ _ := rfl

theorem valid_iff : t ∈ A.valid ↔ ∃ h : A.Possible t, (A.system t h).Cancel := by
  constructor
  · rintro ⟨ht,hc⟩
    exact ⟨ht,hc.transfer ((A.restrict t ht).coarsens (fun i => (A.homeo t ht i).injective))⟩
  · rintro ⟨ht,hc⟩
    exact ⟨ht,hc.transfer ((A.restore t ht).coarsens (fun i => (A.homeo t ht i).symm.injective))⟩

end Scheme

end SharpPeriods.Diagram.Charted

end

/-!
## Size of the admissibility tests

The number of arrows and nodes, the dimensions
of their ambient spaces and the sign budgets
of the supplied graphs are charged together.
-/

noncomputable section

set_option autoImplicit false

open SharpLN.LN Set SharpPeriods.Boxes MeasureTheory
open SharpPeriods.Volumes hiding Fits
open SharpPeriods.Cycles SharpPeriods.Cycles.Size SharpPeriods.Triangulating

namespace SharpPeriods.Diagram.Charted.Scheme

variable {G : Shape} {a k N j l : ℕ} {A : Scheme G a}

structure Bounded (A : Scheme G a) (k N j : ℕ) : Prop where
  small : A.coords.Small k (height N j)
  sets : ∀ i, Low N j (· ∈ A.locus i)
  maps : ∀ i j' e, Low N j (· ∈ A.arrow i j' e)

namespace Bounded

variable (h : A.Bounded k N j)

include h in
theorem size (i : G.Node) : Fits N j (A.dim i) := (Nat.le_add_left ..).trans (h.small.size i)

include h in
theorem nodes (hl : j ≤ l) : Fits N l (Fintype.card G.Node) := by
  rw [Fintype.card_fin]
  exact (show Fits N j G.count from h.small.nodes).widen hl

include h in
theorem small_at (hl : j ≤ l) : A.coords.Small k (height N l) :=
  ⟨fun i => (h.small.size i).trans (hierarchy _ hl),h.small.slots.trans (hierarchy _ hl),
   h.small.degree.trans (hierarchy _ hl),h.small.nodes.trans (hierarchy _ hl),
   fun i r => (h.small.arrows i r).trans (hierarchy _ hl)⟩

include h in
theorem possible : Low N (j+28) A.Possible := by
  refine Low.all (h.nodes (by omega : j ≤ j+27)) fun u =>
    Low.all (h.nodes (by omega : j ≤ j+26)) fun v => ?_
  have he : Fits N (j+25) (Fintype.card (G.Edge u v)) := by
    rw [Fintype.card_fin]
    exact (show Fits N j (G.edges u v) from h.small.arrows u v).widen (by omega)
  refine Low.all he fun e => ?_
  have hl : j ≤ j+5 := by omega
  exact feasible_low ((h.sets v).widen hl) ((h.sets u).widen hl) ((h.maps u v e).widen hl)
    (argument_size h.small.slots (h.size v) (h.size u))

include h in
theorem locus (i : G.Node) : Low N (j+29) (· ∈ (A.coords.frame i).incidence (A.bundle.locus i)) := by
  have hm := ((h.sets i).widen (by omega : j ≤ j+28)).both (h.possible.copy (Copy.left a (A.dim i)))
  refine hm.iff fun x => ?_
  change (x ∈ A.locus i ∧ A.Possible (initial x)) ↔ suffix x ∈ id '' A.mask i (initial x)
  rw [image_id]
  change _ ↔ (Fin.append (initial x) (suffix x) ∈ A.locus i ∧ A.Possible _)
  rw [append_split]

include h in
theorem arrows : A.coords.Maps {t | A.Possible t} (height N j) :=
  fun i r e => ⟨A.arrow i r e,h.maps i r e,fun t ht z => A.reads t ht i r e z⟩

end Bounded

end SharpPeriods.Diagram.Charted.Scheme

end

/-!
## Testing formal cancellation on the admissible slots

The equality tests for two-step composites depend
only on the maps. Compute those tests with all
weights set to zero, then restore the original
weights and retain the patterns that cancel.
-/

noncomputable section

set_option autoImplicit false

open SharpLN.LN Set SharpPeriods.Boxes MeasureTheory
open SharpPeriods.Volumes hiding Fits
open SharpPeriods.Cycles SharpPeriods.Cycles.Size SharpPeriods.Triangulating
open SharpLN.Delineation
open scoped Classical

namespace SharpPeriods.Diagram

variable {G : Shape} {a k N j : ℕ} {B : Bundle G (RealSpace a)}

def Shape.zero (G : Shape) : Shape := { G with weight := fun _ _ _ => 0 }

def Bundle.zero (B : Bundle G (RealSpace a)) : Bundle G.zero (RealSpace a) := ⟨B.X,B.locus,B.map⟩

def Coordinates.zero (F : Coordinates B) : Coordinates B.zero := ⟨F.dim,F.frame⟩

theorem System.no_weights (D : System G.zero) : D.Cancel := by
  intro i r
  simp [Shape.zero]

namespace Charted.Scheme.Bounded

variable {A : Scheme G a} (h : A.Bounded k N j)

def preliminary : Geometry A.bundle.zero k (height N (j+29)) where
  coords := A.coords.zero
  small := by
    have h' := h.small_at (by omega : j ≤ j+29)
    exact ⟨h'.size,h'.slots,h'.degree,h'.nodes,h'.arrows⟩
  valid := {t | A.Possible t}
  guard := h.possible.widen (by omega)
  locus := h.locus
  maps := h.arrows.restrict Subset.rfl (hierarchy _ (by omega : j ≤ j+29))
  cancel _ _ := System.no_weights _

include h in
theorem valid : Low N (j+44) (· ∈ A.valid) := by
  let M := height N (j+29)
  let T := h.preliminary
  have hp := (Refine.predicate (Low.of_signs T.guard (Fits.start le_rfl))).widen (by decide : 0 ≤ 13)
  obtain ⟨s,hs,hv⟩ := T.patterns.both hp
  have hf : ∀ t u, Agrees s t u → t ∈ A.valid → u ∈ A.valid := by
    intro t u he ht
    let W := Triangulating.region s (signature s t)
    have h₁ : t ∈ W := rfl
    have h₂ : u ∈ W := (signature_eq.mpr he).symm
    obtain ⟨hC,hP⟩ := hv W ⟨t,h₁⟩ (region_uniform s (signature s t))
    have h₃ : W ⊆ T.valid := fun _ hw => (hP _ h₁ _ hw).mp ht.1
    have h₄ : (A.bundle.fiber t).Coarsens (A.bundle.fiber u) := hC h₃ t h₁ u h₂
    exact ⟨h₃ h₂,ht.2.transfer h₄⟩
  have he : Low M 14 (· ∈ A.valid) :=
    ⟨s,fun x y hxy => ⟨hf x y hxy,hf y x (fun p h' => (hxy p h').symm)⟩,hs⟩
  exact Signs.mono he (Elementary.upper_at (fits_height N (j+29)) 14)

def geometry : Geometry A.bundle k (height N (j+44)) where
  coords := A.coords
  small := h.small_at (by omega)
  valid := A.valid
  guard := h.valid
  locus i := (h.locus i).widen (by omega)
  maps := h.arrows.restrict (fun _ hx => hx.1) (hierarchy _ (by omega))
  cancel _ ht := ht.2

end Charted.Scheme.Bounded

end SharpPeriods.Diagram