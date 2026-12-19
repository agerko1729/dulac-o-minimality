module

public import PeriodFilling.Absolute
public import PeriodStokes.Select
public import PeriodFilling.Binary

@[expose] public section

/-!
# The absolute homology map of a triangulation
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Filling

open SharpLN.LN Set MeasureTheory Boxes Cycles Cycles.Chains Cycles.Transport Cycles.Transport.Flags
open Triangulating (lin_comp)
open Elementary
open Volumes hiding Fits
open scoped Classical

open Triangulating (Frame)
open CategoryTheory

variable {X : Type} [TopologicalSpace X] {n : ℕ}

abbrev site : RealSpace 0 := 0
abbrev base : Set (RealSpace 0) := {site}

theorem here : site ∈ base := mem_singleton _

abbrev world (X : Type) := Bundle.mk (fun _ : RealSpace 0 => (univ : Set X)) (fun _ => ∅)

def wrap : C(X,(world X).space site) :=
  ⟨fun x => ⟨x,mem_univ _⟩,continuous_id.subtype_mk _⟩

theorem wrap_mem (P : Set X) (x : (world X).space site) : x ∈ wrap '' P ↔ x.val ∈ P :=
  ⟨fun ⟨_,hy,he⟩ => he ▸ hy,fun hy => ⟨x.val,hy,Subtype.ext rfl⟩⟩

theorem wrap_label (P : Set X) : Stokes.Core.label (B := world X) (t := site) (wrap '' P) = fun _ => P := by
  funext t
  change univ ∩ (Subtype.val '' (wrap '' P)) = P
  rw [univ_inter,image_image]
  exact image_id P

variable (T : Triangulation (world X) base)

def view : C(T.K,X) := (incl univ).comp (underlying (T.inFiber site here))

theorem view_embedding [T2Space X] : Topology.IsEmbedding (view T) :=
  Topology.IsEmbedding.subtypeVal.comp (Stokes.Core.chart_embedding T site here)

theorem empty_part : part T.K T.Z = ∅ := by
  ext x
  exact ⟨fun hx => Triangulating.maps_relative (T.inFiber site here) hx,fun h => h.elim⟩

theorem view_bounds {c : Chain T.K n} (h : Bounds (mapping (view T) n c)) : Bounds c := by
  let e := T.inFiber site here
  obtain ⟨w,hw⟩ := h
  have h₁ : w ∈ (mapping (incl (univ : Set X)) (n+1)).range := by
    rw [mapping_range]
    exact fun _ _ _ => mem_univ _
  obtain ⟨b,rfl⟩ := h₁
  rw [boundary_mapping,view,mapping_comp] at hw
  have hh := map_injective (incl univ) Subtype.val_injective _ hw
  have hv : residue {x : (world X).space site | x.val ∈ (world X).boundary site} n
      (mapping (underlying e) n c) = 0 := by
    rw [← hh,residue_boundary]
  have hz := Stokes.reflect_null e (Stokes.Core.chart_injective T site here)
    (Stokes.Core.chart_reflect T site here) (T.fiber_iso site here n) hv
  change residue (part T.K T.Z) n c = 0 at hz
  rw [empty_part] at hz
  exact (bounds_iff _).mpr hz
end SharpPeriods.Filling
