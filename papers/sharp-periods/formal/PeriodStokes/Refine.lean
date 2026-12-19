module

public import PeriodStokes.Cone

@[expose] public section

/-!
# Subdivision and its chain homotopy preserve semialgebraicity
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Stokes

open SharpLN.LN Set MeasureTheory Cycles Volumes Filter
open scoped Topology

open Chains Transport.Flags

variable {X : Type} [TopologicalSpace X] {α : Type} [Fintype α]
  {f : X → Vector α} {n p : ℕ}

def piecesAt (f : X → Vector α) (n : ℕ) : Set (Simp X n) := {σ | Defined (f ∘ σ)}

theorem boundary_at {c : Chain X (n+1)} (h : c ∈ supports (piecesAt f (n+1))) :
    boundary X n c ∈ supports (piecesAt f n) :=
  boundary_support (S := piecesAt f (n+1)) (fun _ h i => defined_face h i) h

theorem coning_at [Segments X] (hf : ∀ t x y, f (line t x y) = (1-t.val) • f x + t.val • f y)
    {c : Chain X n} (h : c ∈ supports (piecesAt f n)) (a : X) :
    coning a n c ∈ supports (piecesAt f (n+1)) :=
  supports_push (T := piecesAt f (n+1)) (S := piecesAt f n) (fun _ h => defined_cone hf h a) h

theorem sides_at {c : Chain (Delta n) p} (h : c ∈ supports (piecesAt (coordinates n) p)) :
    sides n p c ∈ supports (piecesAt (coordinates (n+1)) p) := by
  rw [sides_apply]
  refine Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ ?_)
  have hi : Defined (coordinates (n+1) ∘ front i) :=
    defined_face (σ := ContinuousMap.id _) (u := coordinates (n+1)) (defined_coords _) i
  refine supports_push ?_ h
  exact fun _ h => hi.comp h

theorem fundamental_at (n : ℕ) : fundamental n ∈ supports (piecesAt (coordinates n) n) :=
  supported_atom (defined_coords _)

theorem mesh_at (n : ℕ) : mesh n ∈ supports (piecesAt (coordinates n) n) := by
  induction n with
  | zero => exact fundamental_at 0
  | succ n ih => exact coning_at coordinates_line (sides_at ih) _

theorem connecting_at (n : ℕ) : connecting n ∈ supports (piecesAt (coordinates n) (n+1)) := by
  induction n with
  | zero => exact Submodule.zero_mem _
  | succ n ih =>
    exact coning_at coordinates_line
      (Submodule.sub_mem _ (Submodule.sub_mem _ (fundamental_at _) (mesh_at _)) (sides_at ih)) _

omit [Fintype α] in
theorem action_at {c : Chain X n} (h : c ∈ supports (piecesAt f n)) {v : Chain (Delta n) p}
    (hv : v ∈ supports (piecesAt (coordinates n) p)) : action v c ∈ supports (piecesAt f p) := by
  refine apply_supported _ (fun σ hσ => ?_) h
  rw [action_atom]
  refine supports_push ?_ hv
  exact fun _ hτ => Defined.comp hσ hτ

omit [Fintype α] in
theorem repeated_at {c : Chain X n} (h : c ∈ supports (piecesAt f n)) (k : ℕ) :
    repeated X n k c ∈ supports (piecesAt f n) := by
  induction k with
  | zero => simpa only [repeated_zero] using h
  | succ k ih => rw [repeated_succ]; exact action_at ih (mesh_at _)

theorem pieces_tame {m : ℕ} (f : C(X,RealSpace m)) (n : ℕ) : piecesAt f n = tame f n := by
  ext
  exact tame_iff.symm

theorem boundary_tame {m : ℕ} {f : C(X,RealSpace m)} {c : Chain X (n+1)} (h : c ∈ supports (tame f (n+1))) :
    boundary X n c ∈ supports (tame f n) :=
  boundary_support (fun _ h i => tame_face h i) h

end SharpPeriods.Stokes
