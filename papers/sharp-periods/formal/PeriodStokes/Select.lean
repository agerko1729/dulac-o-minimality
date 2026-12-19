module

public import PeriodStokes.Anchor
public import PeriodTriangulation.Models

@[expose] public section

/-!
# Quantitative triangulation around compact supports
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Stokes

open SharpLN.LN Set MeasureTheory Cycles Volumes Filter
open scoped Topology

open Chains Transport Boxes Triangulating
open Cycles.Size

namespace Core

variable {a m N : ℕ} {X : Type} [TopologicalSpace X] {B : Bundle (RealSpace a) X}
  {F : Frame X m} {t : RealSpace a} {P : Set (B.space t)}

theorem singleton_signs (x : RealSpace a) : Signs {x} 2 := by
  have h := Tests.equations (fun i : Fin a => Rep.var i) (fun i => Rep.const (x i) 1) le_rfl
  have he : {x} = {y | ∀ i, y i = x i} := by ext; simp [funext_iff]
  rw [he]
  exact h

def price (m N : ℕ) := height N (slotsDepth 1 m + 8)

theorem price_le (h : m ≤ N) : price m N ≤ geometry N :=
  (fits_height N _).widen (by unfold slotIndex slotsDepth depth; omega)

/-- The core captures a prescribed compact semialgebraic subset.
Its size and the graph of its realization are bounded in the
same family variables as the original triangulation. -/
theorem select (h : a+m ≤ N) (hs : Signs (F.incidence B.locus) N)
    (hz : Signs (F.incidence B.boundary) N) (hc : IsClosed {x : B.space t | x.val ∈ B.boundary t})
    (hk : IsCompact P) (hp : Signs (F.fiber B t '' P) N) :
    ∃ T : Triangulation B {t}, T.vertices ≤ price m N ∧ ∃ R : T.Realization m (price m N),
      R.coordinates = F.map ∧ P ⊆ range (underlying (T.inFiber t (mem_singleton t))) := by
  let Q : Unit → RealSpace a → Set X := fun _ => label P
  have hs' := Low.of_signs hs (Size.Fits.start le_rfl)
  have hz' := Low.of_signs hz (Size.Fits.start le_rfl)
  have hq : Low N 1 (· ∈ F.incidence (label P)) := by
    rw [label_eq]
    exact hs'.both (Low.of_signs (Tests.pull hp (Copy.right a m)) (Size.Fits.start le_rfl))
  have hN := (Size.Fits.start h).widen (Nat.zero_le 1)
  have hI : Size.Fits N 1 (Fintype.card Unit) := by
    rw [Fintype.card_unit]
    exact one_le_height N 1
  obtain ⟨s,_,hM⟩ := hardt (P := Q) hN hI (hs'.widen (Nat.zero_le _)) (hz'.widen (Nat.zero_le _))
    (fun _ => hq)
  obtain ⟨L⟩ := hM {t} (singleton_nonempty t) (by rintro _ rfl _ rfl; exact fun _ _ => Iff.rfl)
  let M := L.product
  have hu : M.point.val = t := M.point.property
  have hc' : IsClosed {x : B.space M.point.val | x.val ∈ B.boundary M.point.val} := by rwa [hu]
  let T := M.triangulation L.relative hc'
  have hW := Low.of_signs (singleton_signs t) ((Size.Fits.two N).widen (Nat.zero_le (slotsDepth 1 m)))
  let R := M.realization L.description hW (hN.widen (slotsDepth_ge _ _)) L.relative hc'
  exact ⟨T,L.description.size.widen (Nat.le_add_right _ _),R,rfl,
    label_range M (L.preserves ()) (mem_singleton _) hk L.relative hc'⟩

end Core

end SharpPeriods.Stokes
