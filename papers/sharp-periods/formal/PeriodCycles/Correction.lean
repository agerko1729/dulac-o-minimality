module

public import PeriodCycles.Refine
public import PeriodCycles.Straight

@[expose] public section

/-!
# Rounding after subdivision

A second homotopy, with the original first vertex as
apex, will stay entirely in the finite simplicial chains
when applied to a simplicial representative.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Cycles

open CategoryTheory Set Transport

namespace Chains

variable {X E : Type} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}

theorem boundary_repeated (k : ℕ) (c : Chain X (n+1)) :
    boundary X n (repeated X (n+1) k c) = repeated X n k (boundary X n c) := by
  induction k with
  | zero => simp only [repeated_zero]
  | succ k ih => rw [repeated_succ,boundary_refine,ih,repeated_succ]

theorem repeated_within (k : ℕ) {A : Set X} {c : Chain X n} (hc : c ∈ supports (within A n)) :
    repeated X n k c ∈ supports (within A n) := by
  induction k with
  | zero => simpa only [repeated_zero] using hc
  | succ k ih => rw [repeated_succ]; exact action_within _ ih

theorem repeated_point (k : ℕ) (c : Chain X 0) : repeated X 0 k c = c := by
  induction k with
  | zero => exact repeated_zero _
  | succ k ih => rw [repeated_succ,ih,refineChain,mesh,action_fundamental]

variable (r : E → E) (k : ℕ)

def approximate (n : ℕ) := (straightening r n).comp (repeated E n k)

theorem approximate_boundary (c : Chain E (n+1)) :
    boundary E n (approximate r k (n+1) c) = approximate r k n (boundary E n c) := by
  simp only [approximate,LinearMap.comp_apply,boundary_straight,boundary_repeated]

def correction := Recursion.main (fun _ σ => σ (.single 0)) (approximate r k)

def edge := Recursion.side (fun _ σ => σ (.single 0)) (approximate r k)

theorem edge_succ (c : Chain E (n+1)) : edge r k (n+1) c = correction r k n (boundary E n c) := rfl

theorem correction_atom (σ : Simp E n) :
    correction r k n (atom σ) = coning (σ (.single 0)) n
      (atom σ - approximate r k n (atom σ) - edge r k n (atom σ)) :=
  Recursion.main_atom _ _ _

theorem boundary_correction (n : ℕ) (c : Chain E n) :
    boundary E n (correction r k n c) = c - approximate r k n c - edge r k n c :=
  Recursion.boundary_main _ _ (fun _ => by simp [approximate,repeated_point])
    (fun _ => approximate_boundary r k) n c

end Chains

end SharpPeriods.Cycles
