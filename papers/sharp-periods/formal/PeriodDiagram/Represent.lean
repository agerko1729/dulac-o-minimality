module

public import PeriodDiagram.Cover

@[expose] public section

/-!
# Ordinary cycles at individual nodes

A simplicial representative on the barycentric
core gives a bounded singular representative.
Forgetting the triangulation changes a cycle
by an ordinary singular boundary.
-/

noncomputable section

set_option autoImplicit false

open SharpLN.LN Set SharpPeriods.Boxes MeasureTheory
open SharpPeriods.Volumes hiding Fits
open SharpPeriods.Cycles SharpPeriods.Cycles.Size SharpPeriods.Triangulating
open SharpLN.Delineation SharpPeriods.Cycles.Transport.Flags
open SharpPeriods.Cycles.Chains CategoryTheory
open scoped Classical

namespace SharpPeriods.Diagram

variable {X : Type} [TopologicalSpace X] {a n m d : ℕ}
    {B : Cycles.Transport.Bundle (RealSpace a) X} {W : Set (RealSpace a)}

theorem empty_support {A : Set X} (ha : ∀ x, x ∉ A) {x : Chains.Chain X n}
    (hx : x ∈ supports (within A n)) : x = 0 := by
  have he : within A n = ∅ := Set.eq_empty_of_forall_notMem (fun σ h => ha _ (h (.single 0)))
  change x ∈ Finsupp.supported _ _ _ at hx
  rwa [he,Finsupp.supported_empty,Submodule.mem_bot] at hx

theorem same_empty {A : Set X} (ha : ∀ x, x ∉ A) {x y : Chains.Chain X n} {v : Chains.H A n}
    (hx : Represents A n x v) (hy : Represents A n y v) : ∃ u, x - boundary X n u = y := by
  have he : residue A n (x-y) = 0 := by rw [map_sub,hx,hy,sub_self]
  obtain ⟨u,hu⟩ := (residue_eq_zero_iff _).mp he
  have hh := empty_support ha hu
  rw [sub_right_comm,sub_eq_zero] at hh
  exact ⟨u,hh⟩

theorem core_count (T : Triangulation B W) {x : Chains.Chain T.K n} (hx : x ∈ supports (pieces T.K n)) :
    Limited (pieces T.K n) ((2^T.vertices)^(n+1)) x := by
  let f : x.support → pieces T.K n := fun σ => ⟨σ.val,hx σ.2⟩
  have hf : Function.Injective f := fun _ _ h => Subtype.ext (congrArg (fun x : pieces T.K n => x.val) h)
  have he := Fintype.card_le_of_injective f hf
  rw [Fintype.card_coe] at he
  have hq : Fintype.card (Face (Fin T.vertices)) ≤ 2^T.vertices := by
    simpa using Fintype.card_subtype_le (fun F : Finset (Fin T.vertices) => F.Nonempty)
  exact ⟨hx,he.trans ((card_pieces T.K n).trans (Nat.pow_le_pow_left hq _))⟩

theorem core_graph (T : Triangulation B W) (R : T.Realization m d)
    (t : RealSpace a) (ht : t ∈ W) (σ : pieces T.K n) :
    Graph (n+1+d) 0 tail ((R.ambient t).comp ((underlying (T.inFiber t ht)).comp σ.val)) := by
  have hg := Tests.specialize
    (Charts.graph_slice (Charts.entry_poly σ) (fun _ hx => R.contains (Charts.entry_mem σ hx)) R.graph) ht
  apply Graph.of_signs hg (range_tail n)
  intro x
  change _ = Jet.slice (Charts.sliceMap (Charts.entry σ) R.map) t (tail x)
  rw [Charts.slice_apply]
  have he := R.at_simplex σ t ht (exit x)
  rw [show enter (exit x) = x from (chart n).right_inv x] at he
  exact he


theorem core_rep (T : Triangulation B W) (t : RealSpace a) (ht : t ∈ W)
    (v : Chains.H {z : B.space t | z.val ∈ B.boundary t} n) :
    ∃ y ∈ supports (pieces T.K n), Represents {z : B.space t | z.val ∈ B.boundary t} n
      (mapping (underlying (T.inFiber t ht)) n y) v := by
  have := T.fiber_iso t ht n
  obtain ⟨w,hw⟩ := ((ModuleCat.epi_iff_surjective ((Cycles.Transport.singular n).map (T.inFiber t ht))).mp inferInstance) v
  obtain ⟨y,hy,he⟩ := simplicial_representative T.K T.Z (fun _ h => h.1)
    (core_downward T.domain) (core_downward T.boundary) w
  exact ⟨y,hy,hw ▸ he.map (T.inFiber t ht)⟩



theorem ordinary_rep (T : Triangulation B W) (t : RealSpace a) (ht : t ∈ W)
    (ha : ∀ x, x ∉ B.boundary t) {x : Chains.Chain (B.space t) n}
    (hx : IsCycle {z : B.space t | z.val ∈ B.boundary t} n x) :
    ∃ y ∈ supports (pieces T.K n), ∃ u, x-boundary _ n u = mapping (underlying (T.inFiber t ht)) n y := by
  obtain ⟨v,hv⟩ := hx.represents
  obtain ⟨y,hy,he⟩ := core_rep T t ht v
  let S := {z : B.space t | z.val ∈ B.boundary t}
  have hS : ∀ z, z ∉ S := fun z => ha z.val
  exact ⟨y,hy,same_empty hS hv he⟩


theorem node_cycles (T : Triangulation B W) (R : T.Realization m d) (t : RealSpace a) (ht : t ∈ W)
    (ha : ∀ x, x ∉ B.boundary t) {x : Chains.Chain (B.space t) n}
    (hx : IsCycle {z : B.space t | z.val ∈ B.boundary t} n x) :
    ∃ u, Limited {σ : Simp (B.space t) n | Graph (n+1+d) 0 tail ((R.ambient t).comp σ)} ((2^T.vertices)^(n+1))
        (x-boundary (B.space t) n u) := by
  obtain ⟨y,hy,u,hu⟩ := ordinary_rep T t ht ha hx
  refine ⟨u,?_⟩
  rw [hu]
  exact (core_count T hy).push (fun w => (underlying (T.inFiber t ht)).comp w) (fun σ hσ => core_graph T R t ht ⟨σ,hσ⟩)

end SharpPeriods.Diagram

end

/-!
## Bounded representatives at the nodes of a diagram

The support count includes every ordered simplex
of the core. The representative of any given
ordinary cycle can use unrestricted coefficients.
-/

noncomputable section

set_option autoImplicit false

open SharpLN.LN Set SharpPeriods.Boxes MeasureTheory
open SharpPeriods.Volumes hiding Fits
open SharpPeriods.Cycles SharpPeriods.Cycles.Size SharpPeriods.Triangulating
open SharpLN.Delineation SharpPeriods.Cycles.Transport.Flags
open SharpPeriods.Cycles.Chains
open scoped Classical

namespace SharpPeriods.Diagram.Geometry

theorem upper_eq_height (j N : ℕ) : Counts.upper j N = height N j := rfl

attribute [local irreducible] height Counts.upper

variable {G : Shape} {a k n N M : ℕ} {B : Bundle G (RealSpace a)}
    (T : Geometry B k N) (t : RealSpace a)

theorem no_boundary (i : G.Node) :
    Signs ((T.coords.frame i).incidence (B.node i).boundary) N := by
  change Signs ((T.coords.frame i).incidence (fun _ => ∅)) N
  rw [incidence_empty]
  exact ⟨∅,fun _ _ _ => Iff.rfl,by simp,by simp⟩

theorem node_cycle {i : G.Node} {x : Chains.Chain ((B.fiber t).X i) n}
    (h : System.Description.ClosedNode (D := B.fiber t) n i x) :
    IsCycle {z : (B.node i).space t | z.val ∈ (B.node i).boundary t} n x := by
  cases n with
  | zero => trivial
  | succ n =>
    change boundary _ n x ∈ supports _
    rw [show boundary _ n x = 0 from h]
    exact Submodule.zero_mem _

theorem nodes (hN : N ≤ M) : (T.coords.node t).NodeCycles M (height M 210) := by
  intro n hn i x hx
  have hU : Signs (univ : Set (RealSpace a)) M := ⟨∅,fun _ _ _ => Iff.rfl,by simp,by simp⟩
  have hz (u : RealSpace a) : IsClosed {x : (B.node i).space u | x.val ∈ (B.node i).boundary u} :=
    isClosed_empty
  obtain ⟨s,_,hs⟩ := Elementary.models (B := B.node i) ((T.small.size i).trans hN)
    ((T.locus i).mono hN) ((T.no_boundary i).mono hN) hU (fun u _ => hz u)
  obtain ⟨_,A,hv,_,R,hR⟩ := hs t (mem_univ _)
  have ht : t ∈ Triangulating.region s (signature s t) := rfl
  have he : R.ambient t = T.coords.place t i := by rw [Triangulation.Realization.ambient,hR]; rfl
  obtain ⟨u,hu⟩ := node_cycles A R t ht (fun _ hy => hy) (node_cycle t hx)
  rw [he] at hu
  have hn' := (Fits.start hn).add (Fits.one M)
  have hd : Fits M 210 (n+1+Counts.upper 200 M) :=
    (hn'.add (show Fits M 200 (Counts.upper 200 M) from (upper_eq_height ..).le)).widen (by decide)
  have hc : Fits M 210 ((2^A.vertices)^(n+1)) :=
    (((Fits.two M).pow (show Fits M 200 A.vertices from hv.trans (upper_eq_height ..).le)).pow hn').widen (by decide)
  exact ⟨u,hu.larger (fun _ hσ => Graph.bound hσ hd) hc⟩

end SharpPeriods.Diagram.Geometry