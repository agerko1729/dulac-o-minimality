module

public import PeriodFilling.Mesh

@[expose] public section

/-!
# A chain operation compatible along the first face
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Filling

open Set Cycles Cycles.Chains Cycles.Transport

variable {X : Type} [TopologicalSpace X] {n : ℕ}

abbrev Standard := ∀ n, Chain (Delta n) n

def assemble (v : Fin (n+2) → Chain (Delta n) n) :=
  ∑ i, sign i • mapping (front i) n (v i)

theorem action_assemble (v : Fin (n+2) → Chain (Delta n) n) (c : Chain X (n+1)) :
    action (assemble v) c = ∑ i, sign i • action (v i) (omitVertex X i c) := by
  have h : action (X := X) (assemble v) = ∑ i, sign i • (action (v i)).comp (omitVertex X i) := by
    refine ext_atoms (fun _ => ?_)
    simp only [action_atom,assemble,map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,
      LinearMap.comp_apply,omit_atom,face,mapping_comp]
  simp only [h,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.comp_apply]

theorem action_commutes (v : Chain (Delta n) n) (w : Chain (Delta n) n) :
    action v (sides n n w) = sides n n (action v w) := by
  simp only [sides_apply,map_sum,map_smul,action_natural]

theorem action_mesh (v : Fin (n+2) → Chain (Delta n) n) :
    action (assemble v) (mesh (n+1)) = sides n n (action (v 0) (mesh n)) := by
  rw [action_assemble,Fin.sum_univ_succ]
  simp only [omit_mesh_zero,omit_mesh_succ,map_zero,smul_zero,Finset.sum_const_zero,
    add_zero,sign_zero,one_smul,action_commutes]

/-- One subdivision for each dimension. Only the first
face must agree with the subdivision in lower dimension. -/
def Compatible (q : Standard) (n : ℕ) : Prop :=
  q 0 = fundamental 0 ∧ ∀ j < n, ∃ v : Fin (j+2) → Chain (Delta j) j,
    v 0 = q j ∧ boundary (Delta (j+1)) j (q (j+1)) = assemble v

def combined (q : Standard) (n : ℕ) := action (q n) (mesh n)

theorem combined_zero {q : Standard} (h : Compatible q n) : combined q 0 = fundamental 0 := by
  rw [combined,h.1,action_fundamental,mesh]

theorem combined_boundary {q : Standard} (h : Compatible q n) {j : ℕ} (hj : j < n) :
    boundary _ j (combined q (j+1)) = sides j j (combined q j) := by
  obtain ⟨v,hv,he⟩ := h.2 j hj
  rw [combined,← action_boundary,he,action_mesh,hv,combined]

def passage (q : Standard) : ∀ n, Chain (Delta n) (n+1)
  | 0 => 0
  | n+1 => coning (Chains.center (n+1)) (n+1)
      (fundamental (n+1) - combined q (n+1) - sides n (n+1) (passage q n))

theorem passage_boundary {q : Standard} (h : Compatible q n) {j : ℕ} (hj : j < n) :
    boundary _ (j+1) (passage q (j+1)) =
      fundamental (j+1) - combined q (j+1) - sides j (j+1) (passage q j) := by
  induction j with
  | zero =>
    apply cone_fill
    change boundary _ 0 _ = 0
    rw [map_sub,map_sub,combined_boundary h hj,← sides_id,passage,map_zero,map_zero,
      combined_zero h,sub_self,sub_zero]
  | succ j ih =>
    apply cone_fill
    change boundary _ (j+1) _ = 0
    rw [map_sub,map_sub,combined_boundary h hj,← sides_id,boundary_sides,ih (by omega),
      map_sub,map_sub,sides_squared,sub_zero,sub_self]

theorem passage_cycle {q : Standard} (h : Compatible q n) {c : Chain X n} (hc : Closed X n c) :
    boundary X n (action (passage q n) c) = c - action (combined q n) c := by
  cases n with
  | zero => rw [passage,action_zero,map_zero,combined_zero h,action_fundamental,sub_self]
  | succ n =>
    change boundary X n c = 0 at hc
    rw [← action_boundary,passage_boundary h (Nat.lt_succ_self _),action_sub,action_sub,
      action_fundamental,action_sides,hc,map_zero,sub_zero]

end SharpPeriods.Filling
