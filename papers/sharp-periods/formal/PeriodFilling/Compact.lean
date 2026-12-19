module

public import PeriodFilling.Site

@[expose] public section

/-!
# Compact labels pull back to subcomplexes of the core
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Filling

open SharpLN.LN Set MeasureTheory Boxes Cycles Cycles.Chains Cycles.Transport Cycles.Transport.Flags
open Triangulating (lin_comp)
open Elementary
open Volumes hiding Fits
open scoped Classical

open Triangulating (Frame Chart Trivialization)
open Stokes.Core

variable {a m : ℕ} {X : Type} [TopologicalSpace X] {B : Bundle (RealSpace a) X} {F : Frame X m}
  {W : Set (RealSpace a)} {C : Chart W m} (L : Trivialization F B C) {t : RealSpace a} (ht : t ∈ W)
  (hr : C.Respects (F.image B.boundary)) (hc : IsClosed {x : B.space L.point.val | x.val ∈ B.boundary L.point.val})
  {P : Set (B.space t)} (hp : C.Respects (F.image (label P)))

include hp in
theorem label_core (hk : IsCompact P) (x : (L.triangulation hr hc).K) :
    underlying ((L.triangulation hr hc).inFiber t ht) x ∈ P ↔ x.val ∈ core (L.parts (label P)) := by
  let z := underlying (coreMap (L.parts B.locus) L.relative) x
  have he := label_iff L hp ht z
  have h := inside_full (core_subset _ x.property)
  have hh := blend_mem_faces (D := L.parts (label P)) h
  have hl : Lower univ (L.parts (label P)) :=
    lower_of_closed_faces (by rw [(label_compact L hp ht hk).isClosed.closure_eq]; exact inter_subset_left)
  exact he.symm.trans (hh.trans ⟨core_inside hl h,fun hy => core_subset _ hy⟩)

variable {C₀ : Chart base m} (M : Trivialization F (world X) C₀)
  (hr₀ : C₀.Respects (F.image (world X).boundary))
  (hc₀ : IsClosed {x : (world X).space M.point.val | x.val ∈ (world X).boundary M.point.val})

theorem compact_view {P : Set X} (hk : IsCompact P) (hp : C₀.Respects (F.image (fun _ => P))) :
    let T := M.triangulation hr₀ hc₀
    P ⊆ range (view T) ∧ ∀ x y : T.K, view T x ∈ P → support y.val ⊆ support x.val → view T y ∈ P := by
  let T := M.triangulation hr₀ hc₀
  have hL : C₀.Respects (F.image (label (B := world X) (t := site) (wrap '' P))) := by rwa [wrap_label]
  have hK := hk.image wrap.continuous
  constructor
  · intro x hx
    obtain ⟨y,hy⟩ := label_range M hL here hK hr₀ hc₀ (mem_image_of_mem wrap hx)
    exact ⟨y,congrArg Subtype.val hy⟩
  intro x y hx hs
  have he (z : T.K) := label_core M here hr₀ hc₀ hL hK z
  have h₁ := (he x).mp ((wrap_mem _ _).mpr hx)
  have h₂ := core_downward _ _ h₁ _ y.property.1 hs
  exact (wrap_mem _ _).mp ((he y).mpr h₂)
end SharpPeriods.Filling
