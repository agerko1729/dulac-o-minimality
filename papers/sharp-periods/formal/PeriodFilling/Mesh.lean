module

public import PeriodCycles.Refine

@[expose] public section

/-!
# Positionwise cancellation in the barycentric subdivision
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Filling

open Set Cycles Cycles.Chains Cycles.Transport

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {n p : ℕ}

def omitVertex (X : Type) [TopologicalSpace X] (i : Fin (n+2)) : Chain X (n+1) →ₗ[ℂ] Chain X n :=
  push (fun σ => face σ i)

@[simp] theorem omit_atom (i : Fin (n+2)) (σ : Simp X (n+1)) :
    omitVertex X i (atom σ) = atom (face σ i) := push_atom _ _

theorem omit_mapping (i : Fin (n+2)) (f : C(X,Y)) (c : Chain X (n+1)) :
    omitVertex Y i (mapping f (n+1) c) = mapping f n (omitVertex X i c) := by
  have h : (omitVertex Y i).comp (mapping f (n+1)) = (mapping f n).comp (omitVertex X i) :=
    ext_atoms (fun _ => by simp only [LinearMap.comp_apply,mapping_atom,omit_atom]; rfl)
  exact LinearMap.congr_fun h c

theorem omit_sides (i : Fin (n+2)) (c : Chain (Delta p) (n+1)) :
    omitVertex _ i (sides p (n+1) c) = sides p n (omitVertex _ i c) := by
  simp only [sides_apply,map_sum,map_smul,omit_mapping]

theorem omit_first [Segments X] (a : X) (c : Chain X n) :
    omitVertex X 0 (coning a n c) = c := by
  have h : (omitVertex X 0).comp (coning a n) = LinearMap.id :=
    ext_atoms (fun _ => by simp)
  exact LinearMap.congr_fun h c

theorem omit_later [Segments X] (a : X) (c : Chain X (n+1)) (i : Fin (n+2)) :
    omitVertex X i.succ (coning a (n+1) c) = coning a n (omitVertex X i c) := by
  have h : (omitVertex X i.succ).comp (coning a (n+1)) = (coning a n).comp (omitVertex X i) :=
    ext_atoms (fun _ => by simp)
  exact LinearMap.congr_fun h c

theorem omit_mesh_zero (n : ℕ) : omitVertex _ 0 (mesh (n+1)) = sides n n (mesh n) :=
  omit_first _ _

/-- The interior faces of the barycentric subdivision cancel
separately at each position of the omitted vertex. -/
theorem omit_mesh_succ (n : ℕ) (i : Fin (n+1)) : omitVertex _ i.succ (mesh (n+1)) = 0 := by
  induction n with
  | zero =>
    have h : boundary (Delta 1) 0 = omitVertex (Delta 1) 0 - omitVertex (Delta 1) 1 := by
      refine ext_atoms (fun σ => ?_)
      simp [Fin.sum_univ_two,Chains.sign,sub_eq_add_neg]
    have he := boundary_mesh 0
    rw [h,LinearMap.sub_apply,omit_mesh_zero,sub_eq_self] at he
    exact Subsingleton.elim (0 : Fin 1) i ▸ he
  | succ n ih =>
    rw [mesh,omit_later,omit_sides]
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [omit_mesh_zero,sides_squared,map_zero]
    · rw [ih,map_zero,map_zero]

end SharpPeriods.Filling
