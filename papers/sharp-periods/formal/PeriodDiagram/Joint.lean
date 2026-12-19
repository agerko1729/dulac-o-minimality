module

public import PeriodDiagram.Input
public import PeriodDiagram.Charge

@[expose] public section

/-!
# Joint continuity from a compact model of a graph

A relatively closed graph can acquire extra points
at the boundary of its domain in a compactification.
It cannot acquire a second value above a source
point still in its domain.
-/

noncomputable section

set_option autoImplicit false

open SharpLN.LN Set SharpPeriods.Volumes SharpPeriods.Boxes MeasureTheory
open SharpPeriods.Cycles SharpPeriods.Triangulating

namespace SharpPeriods.Diagram

variable {A Y Z U K : Type} [TopologicalSpace A] [TopologicalSpace Y] [TopologicalSpace Z]
    [TopologicalSpace U] [TopologicalSpace K]

theorem graph_closure [T2Space Y] {i : Z → A} {f : Z → Y} (hi : Topology.IsEmbedding i)
    (hf : Continuous f) {x : Z} {y : Y} (h : (i x,y) ∈ closure (range fun z => (i z,f z))) :
    f x = y := by
  have he : range (fun z => (i z,f z)) = Prod.map i id '' f.graph := by
    ext z
    exact ⟨fun ⟨u,hu⟩ => ⟨(u,f u),rfl,hu⟩,fun ⟨(u,v),hv,hv'⟩ => ⟨u,(congrArg (Prod.mk (i u)) hv).trans hv'⟩⟩
  rw [he] at h
  change (x,y) ∈ Prod.map i id ⁻¹' closure (Prod.map i id '' f.graph) at h
  rw [← (hi.prodMap Topology.IsEmbedding.id).isInducing.closure_eq_preimage_closure_image,
    hf.isClosed_graph.closure_eq] at h
  exact h

theorem compact_graph [CompactSpace K] [T2Space A] {c : Z → A} {p : Z → U} {g : Z → Y}
    {f : U × K → A × Y} {S : Set K} (hc : Continuous c) (hp : Continuous p) (hf : Continuous f)
    (hs : ∀ z, ∃ y ∈ S, f (p z,y) = (c z,g z))
    (he : ∀ z y, y ∈ closure S → (f (p z,y)).1 = c z → (f (p z,y)).2 = g z) : Continuous g := by
  apply continuous_iff_isClosed.mpr
  intro T hT
  let F := fun x : Z × K => f (p x.1,x.2)
  have hF : Continuous F := hf.comp ((hp.comp continuous_fst).prodMk continuous_snd)
  let W := {x | x.2 ∈ closure S ∧ (F x).1 = c x.1 ∧ (F x).2 ∈ T}
  have hW : IsClosed W := (isClosed_closure.preimage continuous_snd).inter
    ((isClosed_eq hF.fst (hc.comp continuous_fst)).inter (hT.preimage hF.snd))
  have hv : g ⁻¹' T = Prod.fst '' W := by
    ext z
    constructor
    · intro hz
      obtain ⟨y,hy,hh⟩ := hs z
      exact ⟨(z,y),⟨subset_closure hy,congrArg Prod.fst hh,by change (f (p z,y)).2 ∈ T; rw [hh]; exact hz⟩,rfl⟩
    · rintro ⟨⟨w,y⟩,⟨hy,ha,hb⟩,rfl⟩
      change g w ∈ T
      rw [← he w y hy ha]
      exact hb
  rw [hv]
  exact isClosedMap_fst_of_compactSpace _ hW

variable {n m : ℕ}

theorem pack_append (x : RealSpace n) (y : RealSpace m) :
    pack (Fin.append x y) = Fin.append (pack x) (pack y) := by
  funext i
  induction i using Fin.addCases <;> simp [pack,SharpLN.Presentation.mapped]

theorem initial_continuous : Continuous (initial : RealSpace (n+m) → RealSpace n) :=
  continuous_pi fun i => continuous_apply (Fin.castAdd m i)

end SharpPeriods.Diagram

end

/-!
## Arrows over a compatible parameter piece

The compressed graph in a product cube is a
fixed subset of a compact complex in the model
coordinates. Fiberwise continuity gives joint
continuity on the piece.
-/

noncomputable section

set_option autoImplicit false

open SharpLN.LN Set SharpPeriods.Volumes SharpPeriods.Boxes MeasureTheory
open SharpPeriods.Cycles SharpPeriods.Triangulating

namespace SharpPeriods.Diagram.Coordinates

variable {G : Shape} {a : ℕ} {B : Bundle G (RealSpace a)} {U : Set (RealSpace a)}
  (F : Coordinates B) {i j : G.Node} (e : G.Edge i j)
  {Q : Set (RealSpace (a+(F.dim j+F.dim i)))}
  (hQ : ∀ t ∈ U, ∀ z, Fin.append t z ∈ Q ↔ Fin.append t z ∈ F.arrows i j e)

def compressed (t : RealSpace a) (i : G.Node) (x : (B.fiber t).X i) := (F.frame i).compress x.val

theorem compressed_emb (t : RealSpace a) (i : G.Node) : Topology.IsEmbedding (F.compressed t i) :=
  (F.frame i).compactify.comp Topology.IsEmbedding.subtypeVal

include hQ in
theorem graph_packed (t : U) (z : RealSpace (F.dim j+F.dim i)) :
    Fin.append t.val z ∈ packed Q ↔
      ∃ x : (B.fiber t.val).X j, z = Fin.append (F.compressed t.val j x) (F.compressed t.val i (B.map i j e t.val x)) := by
  simp only [packed,mem_ofPred_eq,initial_append,suffix_append,hQ t.val t.2,arrow_iff]
  constructor
  · rintro ⟨w,⟨x,hx,hy⟩,he⟩
    rw [← join_iff.mpr ⟨hx,hy⟩,pack_append] at he
    exact ⟨x,he⟩
  · rintro ⟨x,rfl⟩
    exact ⟨Fin.append (F.place t.val j x) (F.place t.val i (B.map i j e t.val x)),
      ⟨x,(initial_append ..).symm,(suffix_append ..).symm⟩,(pack_append ..).symm⟩

variable (C : Triangulating.Chart U (F.dim j+F.dim i)) (hc : C.Respects (packed Q))

include hQ hc in
theorem arrow_joint (t : U) : Continuous (B.arrow (Subtype.val : U → _) i j e) := by
  let Z := Space (B := B) U j
  let c := fun x : Z => (F.frame j).compress x.val.2
  let p := fun x : Z => x.val.1
  let g := fun x : Z => (F.frame i).compress (B.arrow Subtype.val i j e x).val.2
  let f := fun x : U × C.shape => (initial (C.map x),suffix (C.map x))
  let S := {y : C.shape | C.total (t,y) ∈ packed Q}
  have hS (u : U) (y : C.shape) : y ∈ S ↔ Fin.append u.val (C.map (u,y)) ∈ packed Q :=
    hc (t,y) (u,y) rfl
  let _ : CompactSpace C.shape := isCompact_iff_compactSpace.mp (compact_downward C.down C.sub)
  have hp : Continuous p := continuous_fst.comp continuous_subtype_val
  have hf : Continuous f := (initial_continuous.comp C.continuous).prodMk (continuous_suffix.comp C.continuous)
  have hg : Continuous g := by
    apply compact_graph (S := S) (c := c) ((F.frame j).compactify.continuous.comp
      (continuous_snd.comp continuous_subtype_val)) hp hf
    · intro x
      let v : (B.fiber (p x).val).X j := ⟨x.val.2,x.2⟩
      let w := Fin.append (F.place (p x).val j v) (F.place (p x).val i (B.map i j e _ v))
      obtain ⟨y,hy⟩ := C.covers (p x) (pack w) (pack_mem _)
      have he : C.map (p x,y) = Fin.append (c x) (g x) := hy.trans (pack_append ..)
      refine ⟨y,(hS _ _).mpr ((F.graph_packed e hQ (p x) _).mpr ⟨v,he⟩),?_⟩
      simp only [f,he,initial_append,suffix_append]
    · intro x y hy he
      let u := p x
      let v : (B.fiber u.val).X j := ⟨x.val.2,x.2⟩
      let r := F.compressed u.val j
      let s := (F.compressed u.val i) ∘ (B.map i j e u.val)
      have hm : MapsTo (fun z => f (u,z)) S (range fun w => (r w,s w)) := by
        intro z hz
        obtain ⟨w,hw⟩ := (F.graph_packed e hQ u _).mp ((hS u z).mp hz)
        refine ⟨w,?_⟩
        simp only [f,hw,initial_append,suffix_append]
        rfl
      have hcl := hm.closure (hf.comp (continuous_const.prodMk continuous_id)) hy
      have hv : (r v,(f (u,y)).2) ∈ closure (range fun w => (r w,s w)) := by
        change (c x,_) ∈ _
        rw [← he]
        exact hcl
      have hr := F.compressed_emb u.val j
      have hs : Continuous s := (F.compressed_emb u.val i).continuous.comp (B.map i j e u.val).continuous
      exact (graph_closure hr hs hv).symm
  have hu : Continuous (fun x : Z => (B.arrow Subtype.val i j e x).val.2) :=
    (F.frame i).compactify.continuous_iff.mpr hg
  exact (hp.prodMk hu).subtype_mk _

end SharpPeriods.Diagram.Coordinates