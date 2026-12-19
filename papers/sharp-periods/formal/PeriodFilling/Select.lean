module

public import PeriodFilling.Present
public import PeriodElementary.Hardt

@[expose] public section

/-!
# An absolute triangulation with compatible compact labels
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

variable {X : Type} [TopologicalSpace X] {m p : ℕ} {N : Budget} {F : Frame X m} {I : Type} [Fintype I]

theorem constant_low {P : Set X} (h : Low N p (· ∈ F.map '' P)) :
    Low N p (· ∈ F.incidence (fun _ : RealSpace 0 => P)) :=
  h.copy (Copy.right 0 m)

/-- Every embedded semialgebraic space admits a finite model
which contains any prescribed finite family of compact labels
as subcomplexes. The estimate is polynomial at fixed dimension. -/
theorem select (h : Low N p (· ∈ range F.map)) (hm : m ≤ N.dimension)
    (P : I → Set X) (hs : Fits N p (Fintype.card I))
    (hk : ∀ i, IsCompact (P i)) (hp : ∀ i, Low N p (· ∈ F.map '' P i)) :
    ∃ A : Atlas N (p+64*m+21) F.map, ∀ i, A.Respects (P i) := by
  let B := world X
  let Q : I → RealSpace 0 → Set X := fun i _ => P i
  have hv : Low N p (· ∈ F.incidence B.locus) := constant_low (P := univ) (by rwa [image_univ])
  have hz : Low N p (· ∈ F.incidence B.boundary) := by
    apply constant_low (P := ∅)
    rw [image_empty]
    exact Low.always False
  have ha : 0+m ≤ N.dimension := by omega
  obtain ⟨s,_,hr⟩ := hardt_poly (P := Q) ha hs hv hz (fun i => constant_low (hp i))
  obtain ⟨L⟩ := hr base (singleton_nonempty site) (by rintro _ rfl _ rfl; exact fun _ _ => Iff.rfl)
  let M := L.product
  have hc : IsClosed {x : B.space M.point.val | x.val ∈ B.boundary M.point.val} := isClosed_empty
  let T := M.triangulation L.relative hc
  let j := slotDepth p m
  have hW : Low N j (· ∈ base) := Low.of_signs (Stokes.Core.singleton_signs site) (Fits.const (by decide))
  let R := realization L.description M hW ha L.relative hc
  have hT : Fits N (j+7) T.vertices := L.description.size.widen (Nat.le_add_right _ _)
  have hF : Short N (m+1) := by unfold Short; omega
  let A := present (F := F) R (model_sparse L.description M) rfl (fits_height N (j+11)) hT hF
  have he : p+64*m+21 = (j+7)+4 := by unfold j; rw [slotDepth_eq]
  rw [he]
  refine ⟨A,fun i => ?_⟩
  have h₀ := compact_view M L.relative hc (hk i) (L.preserves i)
  exact ⟨h₀.1,h₀.2⟩
end SharpPeriods.Filling
