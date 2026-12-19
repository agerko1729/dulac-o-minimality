module

public import PeriodTriangulation.Number
public import PeriodTriangulation.Packed
public import PeriodCycles.Path

@[expose] public section

/-!
# Triangulating an embedded family

The model is the union of the open faces that
map to the family. The inverse is continuous
jointly, by the closed graph into the compact
complex before taking the open faces.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Triangulating

open SharpLN.LN Set MeasureTheory Boxes Cycles Cycles.Size
open Volumes hiding Fits
open Cycles.Transport.Flags Cycles.Chains
open scoped Classical

open Transport

variable {a m : ℕ} {X : Type} [TopologicalSpace X]

structure Frame (X : Type) [TopologicalSpace X] (m : ℕ) where
  map : C(X,RealSpace m)
  embedding : Topology.IsEmbedding map

namespace Frame

variable (F : Frame X m)

def incidence (P : RealSpace a → Set X) : Set (RealSpace (a+m)) :=
  {z | suffix z ∈ F.map '' P (initial z)}

theorem incident (P : RealSpace a → Set X) (t : RealSpace a) (x : X) :
    Fin.append t (F.map x) ∈ F.incidence P ↔ x ∈ P t := by
  simp only [incidence,mem_ofPred_eq,initial_append,suffix_append,mem_image,F.embedding.injective.eq_iff]
  simp

def compress (x : X) := pack (F.map x)

theorem compactify : Topology.IsEmbedding F.compress := (pack_embedding m).comp F.embedding

def image (P : RealSpace a → Set X) := packed (F.incidence P)

theorem image_iff (P : RealSpace a → Set X) (t : RealSpace a) (y : RealSpace m) :
    Fin.append t y ∈ F.image P ↔ ∃ x ∈ P t, F.compress x = y := by
  simp only [image,packed,mem_ofPred_eq,initial_append,suffix_append,incidence,mem_image]
  exact ⟨fun ⟨_,⟨x,hx,he⟩,hh⟩ => ⟨x,hx,(congrArg pack he).trans hh.symm⟩,
    fun ⟨x,hx,he⟩ => ⟨_,⟨x,hx,rfl⟩,he.symm⟩⟩

theorem image_mem (P : RealSpace a → Set X) (t : RealSpace a) (x : X) :
    Fin.append t (F.compress x) ∈ F.image P ↔ x ∈ P t :=
  (packed_mem _ _ _).trans (F.incident P t x)

end Frame

variable {B : Bundle (RealSpace a) X} {W : Set (RealSpace a)} {F : Frame X m} {C : Chart W m}

structure Trivialization (F : Frame X m) (B : Bundle (RealSpace a) X) (C : Chart W m) where
  point : W
  domain : C.Respects (F.image B.locus)

namespace Trivialization

variable (T : Trivialization F B C)

def parts (P : RealSpace a → Set X) := C.parts T.point (F.image P)

abbrev model := unionFaces (T.parts B.locus)

def lift (x : T.model) : C.shape := ⟨C.vector x.val,C.parts_in T.domain T.point x.2⟩

theorem lift_continuous : Continuous T.lift :=
  (C.continuous_vector.comp continuous_subtype_val).subtype_mk _

theorem lift_injective : Function.Injective T.lift := by
  intro x y h
  apply Subtype.ext
  have he := congrArg (fun u => C.tuple u.val) h
  simpa only [lift,Chart.tuple_vector] using he

def raw (z : W × T.model) := C.map (z.1,T.lift z.2)

theorem raw_continuous : Continuous T.raw :=
  C.continuous.comp (continuous_fst.prodMk (T.lift_continuous.comp continuous_snd))

theorem exists_preimage (z : W × T.model) : ∃ x ∈ B.locus z.1.val, F.compress x = T.raw z :=
  (F.image_iff _ _ _).mp ((C.parts_iff T.domain T.point (T.lift z.2).2 _).mp z.2.2)

def run (z : W × T.model) := (T.exists_preimage z).choose

theorem run_mem (z : W × T.model) : T.run z ∈ B.locus z.1.val := (T.exists_preimage z).choose_spec.1

theorem run_raw (z : W × T.model) : F.compress (T.run z) = T.raw z := (T.exists_preimage z).choose_spec.2

theorem continuous : Continuous T.run := by
  apply F.compactify.isInducing.continuous_iff.mpr
  rw [show F.compress ∘ T.run = T.raw from funext T.run_raw]
  exact T.raw_continuous

theorem labels (P : RealSpace a → Set X) (h : C.Respects (F.image P)) (z : W × T.model) :
    z.2.val ∈ unionFaces (T.parts P) ↔ T.run z ∈ P z.1.val := by
  have he := C.parts_iff h T.point (T.lift z.2).2 z.1
  change _ ↔ Fin.append _ (T.raw z) ∈ F.image P at he
  rw [← T.run_raw,F.image_mem] at he
  exact he

def forward (z : W × T.model) : B.total W := ⟨(z.1.val,T.run z),z.1.2,T.run_mem z⟩

theorem forward_continuous : Continuous T.forward :=
  ((continuous_subtype_val.comp continuous_fst).prodMk T.continuous).subtype_mk _

theorem forward_injective : Function.Injective T.forward := by
  intro x y he
  have ht : x.1 = y.1 := Subtype.ext (congrArg (fun z => z.val.1) he)
  have hu : T.run x = T.run y := congrArg (fun z => z.val.2) he
  have hv := congrArg F.compress hu
  rw [run_raw,run_raw] at hv
  exact Prod.ext ht (T.lift_injective (congrArg Prod.snd (C.inj _ _ ht hv)))

def slot (z : B.total W) : W := ⟨z.val.1,z.2.1⟩

theorem slot_continuous : Continuous (slot (B := B) (W := W)) :=
  (continuous_fst.comp continuous_subtype_val).subtype_mk _

def location (z : B.total W) : C.shape := (C.covers (slot z) _ (pack_mem (F.map z.val.2))).choose

theorem location_eq (z : B.total W) : C.map (slot z,location (C := C) (F := F) z) = F.compress z.val.2 :=
  (C.covers (slot z) _ (pack_mem (F.map z.val.2))).choose_spec

theorem location_continuous : Continuous (location (F := F) (C := C) (B := B)) := by
  let : CompactSpace C.shape := isCompact_iff_compactSpace.mp (compact_downward C.down C.sub)
  apply continuous_of_isClosed_graph
  have he : (location (F := F) (C := C) (B := B)).graph =
      {w : B.total W × C.shape | C.map (slot w.1,w.2) = F.compress w.1.val.2} := by
    ext ⟨z,y⟩
    change location (C := C) (F := F) z = y ↔ _
    refine ⟨fun h => by subst y; exact location_eq _,fun h => ?_⟩
    have hh := (location_eq (C := C) (F := F) z).trans h.symm
    exact congrArg Prod.snd (C.inj (slot z,location (F := F) z) (slot z,y) rfl hh)
  rw [he]
  exact isClosed_eq (C.continuous.comp ((slot_continuous.comp continuous_fst).prodMk continuous_snd))
    (F.compactify.continuous.comp (continuous_snd.comp (continuous_subtype_val.comp continuous_fst)))

def project (z : B.total W) : T.model := by
  let x := location (C := C) (F := F) z
  have hx : C.vector (C.tuple x.val) ∈ C.shape := by rw [Chart.vector_tuple]; exact x.2
  refine ⟨C.tuple x.val,(C.parts_iff T.domain T.point hx (slot z)).mpr ?_⟩
  have he : (⟨C.vector (C.tuple x.val),hx⟩ : C.shape) = x := Subtype.ext (C.vector_tuple _)
  rw [he,Chart.total,show C.map (slot z,x) = F.compress _ from location_eq z,F.image_mem]
  exact z.2.2

theorem project_continuous : Continuous T.project :=
  (C.continuous_tuple.comp (continuous_subtype_val.comp location_continuous)).subtype_mk _

theorem lift_project (z : B.total W) : T.lift (T.project z) = location (C := C) (F := F) z :=
  Subtype.ext (C.vector_tuple _)

theorem run_project (z : B.total W) : T.run (slot z,T.project z) = z.val.2 := by
  apply F.compactify.injective
  rw [T.run_raw,raw,lift_project,location_eq]

def homeo : W × T.model ≃ₜ B.total W where
  toFun := T.forward
  invFun z := (slot z,T.project z)
  right_inv z := Subtype.ext (Prod.ext rfl (T.run_project z))
  left_inv z := T.forward_injective (Subtype.ext (Prod.ext rfl (T.run_project (T.forward z))))
  continuous_toFun := T.forward_continuous
  continuous_invFun := slot_continuous.prodMk T.project_continuous

end Trivialization


end SharpPeriods.Triangulating
