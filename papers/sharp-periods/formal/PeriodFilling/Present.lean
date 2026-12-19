module

public import PeriodFilling.Compact
public import PeriodFilling.Pool
public import PeriodFilling.Atlas

@[expose] public section

/-!
# Reading the realization graph on a barycentric core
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

variable {X : Type} [TopologicalSpace X] {m p d k : ℕ} {N : Budget}
  {F : Frame X m} {T : Triangulation (world X) base} (R : T.Realization m d)

theorem LinearSlot.blend {α : Type} [Fintype α] {u : RealSpace k → Vector (Face α)} (h : LinearSlot u) :
    LinearSlot (Flags.blend ∘ u) := by
  intro j
  simpa only [Function.comp_apply,blend_apply,Nat.add_zero] using
    Rep.sum (fun i => (h i).mul (Rep.const (Flags.center i j) 0))

def relationOf (x : Vector (Face (Fin T.vertices))) (y : RealSpace m) :=
  Fin.append (Fin.append site (blend x)) y ∈ mapGraph (box base R.source) R.map

theorem relation_test (hd : Fits N p d) : Binary N p (relationOf R) := by
  constructor
  intro k u v hu hv
  have h₀ : PolyMap (fun _ : RealSpace k => site) 1 := Tests.of_rep (fun i => Rep.const (site i) _)
  exact (Low.of_signs R.graph hd).linear ((h₀.append (Tests.of_rep hu.blend)).append (Tests.of_rep hv))

theorem relation_value (hR : R.coordinates = F.map) (x : T.K) (y : RealSpace m) :
    relationOf R x.val y ↔ y = F.map (view T x) := by
  have he : R.toAmbient site here x = F.map (view T x) := by
    change R.coordinates (view T x) = _
    rw [hR]
  rw [← he,← Stokes.Core.incidence_iff R site here]
  exact (and_iff_right x.property).symm

def present (hs : Sparse (unionFaces T.domain) (m+1)) (hR : R.coordinates = F.map)
    (hd : Fits N (p+4) d) (hv : Fits N p T.vertices) (hm : Short N (m+1)) : Atlas N (p+4) F.map := by
  letI : T2Space X := F.embedding.t2Space
  exact {
    α := Face (Fin T.vertices)
    K := T.K
    std := fun _ h => h.1
    lower := core_downward T.domain
    faces := pool T.domain
    size := pool_count hs (by simpa using hv) hm
    short := fun _ h => hm.down (pool_small h hs)
    covers := fun x h => mem_pool.mpr ⟨x,h,rfl⟩
    inside := fun _ h => pool_inside h
    map := view T
    embedding := view_embedding T
    unique := F.embedding.injective.comp (view_embedding T).injective
    reflect := fun _ _ => view_bounds T
    graph := relationOf R
    test := relation_test R hd
    value := relation_value R hR
  }
end SharpPeriods.Filling
