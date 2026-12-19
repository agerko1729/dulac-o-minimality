module

public import PeriodDiagram.Rates
public import PeriodCycles.Path

@[expose] public section

/-!
# A family of finite diagrams

Arrows act on fibers and preserve the parameter. On a
base change where they are jointly continuous, we obtain
a diagram of total spaces and inclusions of each fiber.
-/

noncomputable section

set_option autoImplicit false

open Set SharpPeriods.Cycles.Chains

namespace SharpPeriods.Diagram

structure Bundle (G : Shape) (T : Type) where
  X : G.Node → TopCat.{0}
  locus : ∀ i, T → Set (X i)
  map : ∀ i j, G.Edge i j → ∀ t, C(↥(locus j t),↥(locus i t))

namespace Bundle

variable {G : Shape} {T R : Type} (B : Bundle G T)

def node (i : G.Node) : Cycles.Transport.Bundle T (B.X i) := ⟨B.locus i,fun _ => ∅⟩

def fiber (t : T) : System G where
  X i := TopCat.of ((B.node i).space t)
  map i j e := B.map i j e t

variable (p : R → T)

abbrev space (i : G.Node) := {z : R × B.X i // z.2 ∈ B.locus i (p z.1)}

def arrow (i j : G.Node) (e : G.Edge i j) (z : B.space p j) : B.space p i :=
  let v := B.map i j e (p z.val.1) ⟨z.val.2,z.property⟩
  ⟨(z.val.1,v.val),v.property⟩

variable [TopologicalSpace R]

def Joint : Prop := ∀ i j e, Continuous (B.arrow p i j e)

def pull (h : B.Joint p) : System G where
  X i := TopCat.of (B.space p i)
  map i j e := ⟨B.arrow p i j e,h i j e⟩

def inside (u : R) (i : G.Node) : Set (B.space p i) := {x | x.val.1 = u}

def land (u : R) {t : T} (ht : p u = t) (i : G.Node) : C((B.node i).space t,B.space p i) :=
  ⟨fun x => ⟨(u,x.val),(congrArg (fun w => x.val ∈ B.locus i w) ht).mpr x.property⟩,
    (continuous_const.prodMk continuous_subtype_val).subtype_mk _⟩

theorem range_land (u : R) {t : T} (ht : p u = t) (i : G.Node) :
    range (B.land p u ht i) = B.inside p u i := by
  subst t
  ext x
  constructor
  · rintro ⟨y,rfl⟩; rfl
  · intro hx
    obtain ⟨⟨w,y⟩,hy⟩ := x
    change w = u at hx
    subst w
    exact ⟨⟨y,hy⟩,rfl⟩

theorem land_embedding (u : R) {t : T} (ht : p u = t) (i : G.Node) :
    Topology.IsEmbedding (B.land p u ht i) := by
  let g := fun z : B.space p i => z.val.2
  have hg : Continuous g := continuous_snd.comp continuous_subtype_val
  have he : Topology.IsEmbedding (g ∘ B.land p u ht i) := Topology.IsEmbedding.subtypeVal
  exact Topology.IsEmbedding.of_comp (B.land p u ht i).continuous hg he

def includeAt (h : B.Joint p) (u : R) {t : T} (ht : p u = t) : (B.fiber t).Morphism (B.pull p h) where
  map := B.land p u ht
  comm i j e := by subst t; rfl

theorem include_inj (h : B.Joint p) (u : R) {t : T} (ht : p u = t) : (B.includeAt p h u ht).Injective :=
  fun i => (B.land_embedding p u ht i).injective

end Bundle

end SharpPeriods.Diagram

end

/-!
## Changing the base

A path in a parameter piece projects to the total
diagram on the piece. Its endpoint inclusions
commute with projection.
-/

noncomputable section

set_option autoImplicit false

open Set SharpPeriods.Cycles.Chains

namespace SharpPeriods.Diagram.Bundle

variable {G : Shape} {T R S : Type} [TopologicalSpace R] [TopologicalSpace S]
    (B : Bundle G T) {p : R → T} {q : S → T} (f : C(S,R)) (hf : ∀ u, p (f u) = q u)

def projectSpace (i : G.Node) : C(B.space q i,B.space p i) where
  toFun x := ⟨(f x.val.1,x.val.2),(congrArg (fun y => x.val.2 ∈ B.locus i y) (hf x.val.1)).mpr x.property⟩
  continuous_toFun := ((f.continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
    (continuous_snd.comp continuous_subtype_val)).subtype_mk _

theorem comm_value (i j : G.Node) (e : G.Edge i j) {s t : T} (he : s = t)
    (x : B.X j) (hs : x ∈ B.locus j s) (ht : x ∈ B.locus j t) :
    (B.map i j e s ⟨x,hs⟩).val = (B.map i j e t ⟨x,ht⟩).val := by subst t; rfl

theorem project_arrow (i j : G.Node) (e : G.Edge i j) (x : B.space q j) :
    B.projectSpace f hf i (B.arrow q i j e x) = B.arrow p i j e (B.projectSpace f hf j x) :=
  Subtype.ext (Prod.ext rfl (B.comm_value i j e (hf _).symm _ _ _))

include hf in
theorem joint_change (h : B.Joint p) : B.Joint q := by
  intro i j e
  let g := fun x : B.space q j => (B.arrow q i j e x).val.2
  have he : g = fun x => (B.arrow p i j e (B.projectSpace f hf j x)).val.2 :=
    funext fun x => congrArg (fun z : B.space p i => z.val.2) (B.project_arrow f hf i j e x)
  have hc : Continuous g := by
    rw [he]
    exact (continuous_snd.comp continuous_subtype_val).comp ((h i j e).comp (B.projectSpace f hf j).continuous)
  exact ((continuous_fst.comp continuous_subtype_val).prodMk hc).subtype_mk _

variable (hp : B.Joint p) (hq : B.Joint q)

def change : (B.pull q hq).Morphism (B.pull p hp) where
  map := B.projectSpace f hf
  comm i j e := ContinuousMap.ext (B.project_arrow f hf i j e)

theorem change_include (u : S) {v : R} (hv : f u = v) {t : T} (hu : q u = t) (ht : p v = t) :
    (B.change f hf hp hq).comp (B.includeAt q hq u hu) = B.includeAt p hp v ht := by
  subst v
  rfl

variable [TopologicalSpace T] {y z : T} (γ : Path y z) (k : ℕ)

def Travels (c : (B.fiber y).H k) (d : (B.fiber z).H k) : Prop :=
  ∃ h : B.Joint γ, (B.includeAt γ h 0 γ.source).classes k c = (B.includeAt γ h 1 γ.target).classes k d

theorem Travels.project {U : Set T} (h : B.Joint (Subtype.val : U → T)) (hy : y ∈ U) (hz : z ∈ U)
    (hγ : ∀ u, γ u ∈ U) {c : (B.fiber y).H k} {d : (B.fiber z).H k} (ht : B.Travels γ k c d) :
    (B.includeAt _ h ⟨y,hy⟩ rfl).classes k c = (B.includeAt _ h ⟨z,hz⟩ rfl).classes k d := by
  obtain ⟨a,ha⟩ := ht
  let f : C(unitInterval,↥U) := ⟨fun u => ⟨γ u,hγ u⟩,γ.continuous.subtype_mk _⟩
  let g := B.change f (fun _ => rfl) h a
  have he : g.comp (B.includeAt γ a 0 γ.source) = B.includeAt _ h ⟨y,hy⟩ rfl :=
    B.change_include f _ h a _ (Subtype.ext γ.source) _ _
  have he' : g.comp (B.includeAt γ a 1 γ.target) = B.includeAt _ h ⟨z,hz⟩ rfl :=
    B.change_include f _ h a _ (Subtype.ext γ.target) _ _
  rw [← he,← he',System.Morphism.classes_comp,System.Morphism.classes_comp,ha]

end SharpPeriods.Diagram.Bundle

end

/-!
## Equality of two-step composites

The formal sums still cancel if more composites are
identified. Thus cancellation can be tested on one
fiber where the equality pattern persists.
-/

noncomputable section

set_option autoImplicit false

open Set SharpPeriods.Cycles.Chains

namespace SharpPeriods.Diagram

abbrev Shape.Two (G : Shape) (i j : G.Node) := Σ t, G.Edge i t × G.Edge t j

namespace System

variable {G : Shape} (D E : System G) {i j : G.Node}

def run (a : G.Two i j) : C(D.X j,D.X i) := (D.map i _ a.2.1).comp (D.map _ j a.2.2)

def Coarsens : Prop := ∀ i j (a b : G.Two i j), D.run a = D.run b → E.run a = E.run b

variable {D E}

theorem Cancel.transfer (h : D.Cancel) (he : D.Coarsens E) : E.Cancel := by
  intro i j
  classical
  let F := fun u : C(D.X j,D.X i) =>
    if hu : ∃ a : G.Two i j, D.run a = u then atom (E.run hu.choose) else 0
  have ht (a : G.Two i j) : F (D.run a) = atom (E.run a) := by
    have ha : ∃ b : G.Two i j, D.run b = D.run a := ⟨a,rfl⟩
    dsimp only [F]
    rw [dite_eq_left ha,he i j _ _ ha.choose_spec]
  have hb (t : G.Node) (e : G.Edge i t) (f : G.Edge t j) :
      F ((D.map i t e).comp (D.map t j f)) = atom ((E.map i t e).comp (E.map t j f)) := ht ⟨t,e,f⟩
  have hz := congrArg (extend F) (h i j)
  simpa only [map_sum,map_smul,extend_atom,map_zero,hb] using hz

theorem Morphism.comm_run (f : D.Morphism E) (a : G.Two i j) :
    (f.map i).comp (D.run a) = (E.run a).comp (f.map j) := by
  unfold run
  rw [← ContinuousMap.comp_assoc,f.comm,ContinuousMap.comp_assoc,f.comm,ContinuousMap.comp_assoc]

theorem Morphism.coarsens (f : D.Morphism E) (hi : f.Injective) : E.Coarsens D := by
  intro i j a b he
  have ht : (f.map i).comp (D.run a) = (f.map i).comp (D.run b) := by rw [f.comm_run,f.comm_run,he]
  exact ContinuousMap.ext fun x => hi i (DFunLike.congr_fun ht x)

end System

namespace Bundle

variable {G : Shape} {T R : Type} [TopologicalSpace R] (B : Bundle G T) {p : R → T} (h : B.Joint p)

theorem run_eq {i j : G.Node} (a b : G.Two i j) :
    (B.pull p h).run a = (B.pull p h).run b ↔ ∀ u, (B.fiber (p u)).run a = (B.fiber (p u)).run b := by
  constructor
  · intro he u
    exact (B.includeAt p h u rfl).coarsens (B.include_inj p h u rfl) _ _ a b he
  · intro he
    refine ContinuousMap.ext fun x => ?_
    have hz := DFunLike.congr_fun (he x.val.1) ⟨x.val.2,x.property⟩
    exact Subtype.ext (Prod.ext rfl (congrArg Subtype.val hz))

theorem cancel_of_fiber (t : T) (hc : (B.fiber t).Cancel)
    (he : ∀ u, (B.fiber t).Coarsens (B.fiber (p u))) : (B.pull p h).Cancel :=
  hc.transfer (fun i j a b ht => (B.run_eq h a b).mpr (fun u => he u i j a b ht))

theorem cancel_of_pull (hc : (B.pull p h).Cancel) (u : R) : (B.fiber (p u)).Cancel :=
  hc.transfer ((B.includeAt p h u rfl).coarsens (B.include_inj p h u rfl))

end Bundle

end SharpPeriods.Diagram