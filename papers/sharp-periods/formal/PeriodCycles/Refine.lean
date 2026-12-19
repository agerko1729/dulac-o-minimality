module

public import PeriodCycles.Natural
public import PeriodCycles.Classes

@[expose] public section

/-!
# Barycentric subdivision preserves relative singular classes

The standard chain is obtained by coning the subdivided
faces to the barycenter. A second cone recursion joins
subdivision to the identity. Both operations preserve
chains lying in any given subset.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Cycles

open CategoryTheory Set Transport

namespace Chains

variable {X : Type} [TopologicalSpace X] {n : ℕ}

def center (n : ℕ) : Delta n := baryPoint (fun _ => ((n+1 : ℕ) : ℝ)⁻¹)
  (fun _ => by positivity) (by simp [show (n:ℝ)+1 ≠ 0 by positivity])

def mesh : ∀ n, Chain (Delta n) n
  | 0 => fundamental 0
  | n+1 => coning (center (n+1)) n (sides n n (mesh n))

theorem boundary_mesh (n : ℕ) : boundary _ n (mesh (n+1)) = sides n n (mesh n) := by
  induction n with
  | zero =>
    apply cone_fill
    rw [mesh,sides_id]
    exact boundary_closed _ _
  | succ n ih =>
    apply cone_fill
    change boundary _ n (sides (n+1) (n+1) (mesh (n+1))) = 0
    rw [boundary_sides,ih,sides_squared]

def refineChain (X : Type) [TopologicalSpace X] (n : ℕ) : Chain X n →ₗ[ℂ] Chain X n :=
  action (mesh n)

theorem boundary_refine (c : Chain X (n+1)) :
    boundary X n (refineChain X (n+1) c) = refineChain X n (boundary X n c) := by
  simp only [refineChain,← action_boundary,boundary_mesh,action_sides]

def connecting : ∀ n, Chain (Delta n) (n+1)
  | 0 => 0
  | n+1 => coning (center (n+1)) (n+1)
      (fundamental (n+1) - mesh (n+1) - sides n (n+1) (connecting n))

theorem connecting_boundary (n : ℕ) :
    boundary _ (n+1) (connecting (n+1)) =
      fundamental (n+1) - mesh (n+1) - sides n (n+1) (connecting n) := by
  induction n with
  | zero =>
    apply cone_fill
    change boundary _ 0 _ = 0
    rw [map_sub,map_sub,boundary_mesh,← sides_id,connecting,map_zero,map_zero,mesh,sub_self,sub_zero]
  | succ n ih =>
    apply cone_fill
    change boundary _ (n+1) _ = 0
    rw [map_sub,map_sub,boundary_mesh,← sides_id,boundary_sides,ih,map_sub,map_sub,sides_squared,sub_zero,sub_self]

def bridge (X : Type) [TopologicalSpace X] (n : ℕ) : Chain X n →ₗ[ℂ] Chain X (n+1) :=
  action (connecting n)

theorem bridge_boundary (c : Chain X (n+1)) :
    boundary X (n+1) (bridge X (n+1) c) =
      c - refineChain X (n+1) c - bridge X n (boundary X n c) := by
  simp only [bridge,refineChain,← action_boundary,connecting_boundary,action_sub,action_fundamental,action_sides]

theorem refine_represents {A : Set X} {c : Chain X n} {v : H A n}
    (h : Represents A n c v) : Represents A n (refineChain X n c) v := by
  cases n with
  | zero => simpa only [refineChain,mesh,action_fundamental] using h
  | succ n =>
    have hb := action_within (connecting n) (boundary_relative A n h)
    have hz := residue_boundary A (n+1) (bridge X (n+1) c)
    rw [bridge_boundary,map_sub,map_sub,show residue A _ (bridge X n _) = 0 from
      residue_relative A _ hb,sub_zero,sub_eq_zero] at hz
    exact hz.symm.trans h

def repeated (X : Type) [TopologicalSpace X] (n k : ℕ) : Chain X n →ₗ[ℂ] Chain X n :=
  (refineChain X n)^k

@[simp] theorem repeated_zero (c : Chain X n) : repeated X n 0 c = c := by simp [repeated]

theorem repeated_succ (k : ℕ) (c : Chain X n) :
    repeated X n (k+1) c = refineChain X n (repeated X n k c) := by simp [repeated,pow_succ']

theorem repeated_natural {Y : Type} [TopologicalSpace Y] (f : C(X,Y)) (k : ℕ) (c : Chain X n) :
    repeated Y n k (mapping f n c) = mapping f n (repeated X n k c) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [repeated_succ,repeated_succ,ih]
    exact action_natural _ _ _

theorem repeated_represents {A : Set X} {c : Chain X n} {v : H A n}
    (h : Represents A n c v) (k : ℕ) : Represents A n (repeated X n k c) v := by
  induction k with
  | zero => simpa only [repeated_zero] using h
  | succ k ih => rw [repeated_succ]; exact refine_represents ih

end Chains

end SharpPeriods.Cycles
