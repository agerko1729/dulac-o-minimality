module

public import PeriodStokes.Incidence

@[expose] public section

/-!
# Relative cycles supported in a compact core
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Stokes

open SharpLN.LN Set MeasureTheory Cycles Volumes Filter
open scoped Topology

open Chains Transport Transport.Flags CategoryTheory

namespace Core

variable {v a n m N : ℕ} {D E Q : Set (Face (Fin v))}

/-- Closed unions of open faces of the ambient simplex
lie entirely in the barycentric core of the domain. -/
theorem contained (hQ : Q ⊆ D) (hc : IsClosed (unionFaces Q))
    (x : unionFaces D) (hx : x.val ∈ unionFaces Q) :
    x ∈ range (underlying (coreMap D E)) := by
  let y := (onFaces D).symm x
  have he : blend y.val = x.val := congrArg Subtype.val ((onFaces D).apply_symm_apply x)
  have h := inside_full y.property
  have hy : y.val ∈ inside Q := (blend_mem_faces h).mp (he.symm ▸ hx)
  have hl : Lower univ Q := lower_of_closed_faces (by rw [hc.closure_eq]; exact inter_subset_left)
  exact ⟨⟨y.val,core_mono hQ (core_inside hl h hy)⟩,Subtype.ext he⟩

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {A : Set X} {Z : Set Y}

theorem pair_inverse (e : pair A ≅ pair Z) (x : X) : underlying e.inv (underlying e.hom x) = x :=
  congrArg (fun f : pair A ⟶ pair A => underlying f x) e.hom_inv_id

theorem pair_reflect (e : pair A ≅ pair Z) {x : X} (h : underlying e.hom x ∈ Z) : x ∈ A := by
  rw [← pair_inverse e x]
  exact Triangulating.maps_relative _ h

variable {B : Bundle (RealSpace a) X} {W : Set (RealSpace a)} (T : Triangulation B W)
  (t : RealSpace a) (ht : t ∈ W)

theorem chart_injective : Function.Injective (underlying (T.inFiber t ht)) := by
  intro x y he
  have h := Function.LeftInverse.injective (pair_inverse (T.fiberIso t ht)) he
  have hb : blend x.val = blend y.val := congrArg (fun z : unionFaces T.domain => z.val) h
  apply Subtype.ext
  exact blend_inj x.2.1.1 x.2.2.1 y.2.1.1 y.2.2.1 hb

theorem chart_reflect :
    (underlying (T.inFiber t ht)) ⁻¹' {x | x.val ∈ B.boundary t} ⊆ part T.K T.Z := by
  intro x hx
  have h : blend x.val ∈ unionFaces T.boundary :=
    pair_reflect (T.fiberIso t ht) (x := underlying (coreMap T.domain T.boundary) x) hx
  exact core_inside (lower_of_closed_faces T.closed) x.property
    ((blend_mem_faces (inside_full (core_subset _ x.property))).mp h)

theorem chart_embedding [T2Space X] : Topology.IsEmbedding (underlying (T.inFiber t ht)) := by
  let : CompactSpace T.K := isCompact_iff_compactSpace.mp (compact_core T.domain)
  exact ((underlying (T.inFiber t ht)).continuous.isClosedEmbedding (chart_injective T t ht)).isEmbedding

theorem ambient_injective (R : T.Realization m N) (hi : Function.Injective R.coordinates) :
    Function.Injective (R.toAmbient t ht) :=
  hi.comp (Subtype.val_injective.comp (chart_injective T t ht))

theorem chart_filling [T2Space X] (R : T.Realization m N) (hi : Function.Injective R.coordinates)
    {c : Chain (B.space t) n} (hc : c ∈ supports (tame (R.ambient t) n))
    (hC : c ∈ supports (within (range (underlying (T.inFiber t ht))) n))
    (hz : residue {x : B.space t | x.val ∈ B.boundary t} n c = 0) :
    Fills {x : B.space t | x.val ∈ B.boundary t} (R.ambient t) c := by
  obtain ⟨d,rfl⟩ := lift_chain (chart_embedding T t ht) hC
  have hd : d ∈ supports (piecesAt (incl T.K) n) := by
    rw [← pieces_tame] at hc
    refine supports_mono ?_ (reflect_mapping (chart_injective T t ht) hc)
    exact fun _ hσ => defined_inverse R t ht (ambient_injective T t ht R hi) hσ
  have he := reflect_null (T.inFiber t ht) (chart_injective T t ht) (chart_reflect T t ht) (T.fiber_iso t ht n) hz
  have hh := (polyhedron_kernel (fun _ h => h.1) (core_downward T.domain) (core_downward T.boundary) hd).mp he
  exact hh.map (T.inFiber t ht) (fun _ hσ => defined_forward R t ht hσ)

end Core

end SharpPeriods.Stokes
