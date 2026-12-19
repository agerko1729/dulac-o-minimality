module

public import PeriodFilling.Choose

@[expose] public section

/-!
# Compatible subdivisions of the faces of a simplex
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Filling

open Set Cycles Cycles.Chains Cycles.Transport

open Transport.Flags

variable {α : Type} [Fintype α] {n : ℕ}

theorem side_closed {σ : Simp (Vector α) (n+1)} (h : Adapted σ)
    (ho : ∀ i, Oriented n (face σ i)) : Closed _ n (side σ) := by
  cases n with
  | zero =>
    change Chains.mass _ _ = 0
    rw [← mass_mapping σ,mapping_side,rectify_zero,LinearMap.id_apply,mass_boundary]
  | succ n =>
    change boundary _ n _ = 0
    apply map_injective σ h.injective n
    rw [← boundary_mapping,mapping_side,map_zero]
    have he : boundary _ n (rectify α (n+1) (boundary _ (n+1) (atom σ))) =
        rectify α n (boundary _ n (boundary _ (n+1) (atom σ))) := by
      rw [boundary_atom]
      simp only [map_sum,map_smul,(ho _).boundary]
    rw [he,boundary_squared,map_zero]

theorem replace_spec {σ : Simp (Vector α) n} (h : Adapted σ) :
    Oriented n σ ∧ mapping σ n (replace n σ) ∈ supports (geometric α n) := by
  induction n with
  | zero =>
    refine ⟨trivial,?_⟩
    simp only [replace,fundamental,mapping_atom,ContinuousMap.comp_id]
    exact supported_atom h.point
  | succ n ih =>
    have hi (i) := ih (h.face i)
    apply pick_eq h (side_closed h (fun i => (hi i).1))
    rw [mapping_side,boundary_atom,map_sum]
    refine Submodule.sum_mem _ (fun i _ => ?_)
    rw [map_smul,rectify_atom]
    exact Submodule.smul_mem _ _ (hi i).2

/-- The chain chosen at the top restricts along the successive
first faces to a family of compatible chains. -/
def system : ∀ n, Simp (Vector α) n → Standard
  | 0, _ => fundamental
  | n+1, σ => Function.update (system n (face σ 0)) (n+1) (replace (n+1) σ)

theorem system_top (σ : Simp (Vector α) n) : system n σ n = replace n σ := by
  cases n with
  | zero => rfl
  | succ n => simp only [system,Function.update_self]

theorem system_lower (σ : Simp (Vector α) (n+1)) {j : ℕ} (hj : j ≤ n) :
    system (n+1) σ j = system n (face σ 0) j := by
  rw [system,Function.update_of_ne (by omega : j ≠ n+1)]

theorem system_compatible {σ : Simp (Vector α) n} (h : Adapted σ) : Compatible (system n σ) n := by
  induction n with
  | zero => exact ⟨rfl,fun j hj => (Nat.not_lt_zero j hj).elim⟩
  | succ n ih =>
    have hh := ih (h.face 0)
    refine ⟨(system_lower σ (Nat.zero_le _)).trans hh.1,fun j hj => ?_⟩
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj | rfl
    · rw [system_lower σ hj.le,system_lower σ hj]
      exact hh.2 j hj
    · rw [system_lower σ le_rfl,system_top,system_top]
      exact ⟨fun i => replace _ (face σ i),rfl,(replace_spec h).1⟩

end SharpPeriods.Filling
