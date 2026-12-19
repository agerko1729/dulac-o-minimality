module

public import PeriodStokes.Refine
public import PeriodCycles.Kernel

@[expose] public section

/-!
# Rounding through semialgebraic chains
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Stokes

open SharpLN.LN Set MeasureTheory Cycles Volumes Filter
open scoped Topology

open Chains Transport.Flags

variable {α : Type} [Fintype α] {A Z : Set (Vector α)} {n : ℕ}

theorem finite_at {c : Chain A n} (h : c ∈ supports (pieces A n)) :
    c ∈ supports (piecesAt (incl A) n) := by
  refine supports_mono ?_ h
  rintro σ ⟨w,hw⟩
  change Defined ((incl A).comp σ)
  change affine _ = (incl A).comp σ at hw
  rw [← hw]
  exact defined_affine _

theorem rounding_at (r : Vector α → Vector α) {c : Chain (Vector α) n}
    (hc : c ∈ supports (piecesAt id n)) :
    connectingMap r n c ∈ supports (piecesAt id (n+1)) := by
  have step (k) (σ : Simp (Vector α) k) (hσ : σ ∈ piecesAt id k)
      (hs : sideMap r k (atom σ) ∈ supports (piecesAt id k)) :
      connectingMap r k (atom σ) ∈ supports (piecesAt id (k+1)) := by
    rw [connecting_atom]
    apply coning_at (fun _ _ _ => rfl)
    exact Submodule.sub_mem _ (Submodule.sub_mem _ (supported_atom hσ) (supported_atom (defined_affine _))) hs
  induction n with
  | zero => exact apply_supported _ (S := piecesAt id _) (fun σ hσ => step _ _ hσ (Submodule.zero_mem _)) hc
  | succ n ih =>
    refine apply_supported _ (S := piecesAt id _) (fun σ hσ => step _ _ hσ ?_) hc
    rw [side_succ]
    exact ih (boundary_at (supported_atom hσ))

/-- A small cycle is homologous through semialgebraic chains
to a finite simplicial cycle. -/
theorem round_cycle (ha : Downward A) (hz : Downward Z)
    {c : Chain A n} {v : H (part A Z) n} (hc : Represents (part A Z) n c v)
    (ht : c ∈ supports (piecesAt (incl A) n))
    (hs : mapping (incl A) n c ∈ supports (admissible α n)) :
    ∃ e ∈ supports (pieces A n), Represents (part A Z) n e v ∧
      ∃ w ∈ supports (piecesAt (incl A) (n+1)),
        c - e - boundary A n w ∈ supports (within (part A Z) n) := by
  let x := mapping (incl A) n c
  have hx : x ∈ supports (within A n) := mapping_within (incl A) (fun y => y.property) _
  have hT : x ∈ supports (piecesAt id n) := by
    refine supports_push ?_ ht
    exact fun _ h => h
  obtain ⟨e,he',he⟩ := lift_finite (straightening_mem ha hs hx)
  have hw := connecting_mem ha hs hx
  rw [← mapping_range] at hw
  obtain ⟨w,hw⟩ := hw
  have hw' : w ∈ supports (piecesAt (incl A) (n+1)) :=
    reflect_mapping (f := incl A) Subtype.val_injective (hw.symm ▸ rounding_at rounded hT)
  have hd : mapping (incl A) n (c - e - boundary A n w) = sideMap rounded n x := by
    rw [map_sub,map_sub,he,← boundary_mapping,hw,boundary_connecting]
    exact sub_sub_cancel _ _
  have hr : c - e - boundary A n w ∈ supports (within (part A Z) n) :=
    reflect_mapping (f := incl A) Subtype.val_injective (hd.symm ▸ side_relative hz hc hs)
  have hh := residue_relative (part A Z) n hr
  rw [map_sub,map_sub,residue_boundary,sub_zero,sub_eq_zero] at hh
  exact ⟨e,he',hh.symm.trans hc,w,hw',hr⟩

end SharpPeriods.Stokes
