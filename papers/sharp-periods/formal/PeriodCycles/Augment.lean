module

public import PeriodCycles.Cone

@[expose] public section

/-!
# The augmented boundary of a cone

In degree zero the extra endpoint has coefficient equal
to the negative of the total mass of the zero-chain.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Cycles

open CategoryTheory Set Transport Convexity

namespace Chains

variable {E : Type} [TopologicalSpace E] [Segments E]

theorem front_last (x : Delta 0) : front 1 x = join 0 x := by
  ext i
  fin_cases i
  · have h := front_other (1 : Fin 2) x 0
    simpa using h
  · change (front 1 x).weights 1 = (join 0 x).weights (Fin.succ 0)
    rw [front_self,join_succ]
    simp

theorem face_one (a : E) (σ : Simp E 0) : face (cone a σ) 1 = ContinuousMap.const _ a := by
  ext x
  simp only [face,ContinuousMap.comp_apply,front_last,cone_join,line_zero,ContinuousMap.const_apply]

def mass (X : Type) [TopologicalSpace X] : Chain X 0 →ₗ[ℂ] ℂ := extend (fun _ => 1)

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

@[simp] theorem mass_atom (σ : Simp X 0) : mass X (atom σ) = 1 := extend_atom _ _

@[simp] theorem mass_boundary (c : Chain X 1) : mass X (boundary X 0 c) = 0 := by
  have h : (mass X).comp (boundary X 0) = 0 :=
    ext_atoms (fun σ => by simp [Fin.sum_univ_two,sign])
  exact LinearMap.congr_fun h c

theorem mass_mapping (f : C(X,Y)) (c : Chain X 0) : mass Y (mapping f 0 c) = mass X c := by
  have h : (mass Y).comp (mapping f 0) = mass X := ext_atoms (fun σ => by simp)
  exact LinearMap.congr_fun h c

theorem boundary_cone_zero (a : E) (c : Chain E 0) :
    boundary E 0 (coning a 0 c) = c - mass E c • atom (ContinuousMap.const (Delta 0) a) := by
  have h : (boundary E 0).comp (coning a 0) =
      LinearMap.id - (mass E).smulRight (atom (ContinuousMap.const (Delta 0) a)) := by
    refine ext_atoms fun σ => ?_
    simp [Fin.sum_univ_two,sign,face_one,sub_eq_add_neg]
  exact LinearMap.congr_fun h c

/-- Zero in the augmented differential. -/
def Closed (X : Type) [TopologicalSpace X] : ∀ n, Chain X n → Prop
  | 0, c => mass X c = 0
  | n+1, c => boundary X n c = 0

theorem boundary_closed (n : ℕ) (c : Chain X (n+1)) : Closed X n (boundary X n c) := by
  cases n with
  | zero => exact mass_boundary c
  | succ n => exact boundary_squared c

theorem cone_fill (a : E) {n : ℕ} {c : Chain E n} (h : Closed E n c) :
    boundary E n (coning a n c) = c := by
  cases n with
  | zero => rw [boundary_cone_zero,show mass E _ = 0 from h,zero_smul,sub_zero]
  | succ n => rw [boundary_cone,show boundary E _ _ = 0 from h,map_zero,sub_zero]

end Chains

end SharpPeriods.Cycles
