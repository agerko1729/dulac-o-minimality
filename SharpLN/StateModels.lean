module

public import SharpLN.StateDifferentials
public import SharpLN.RetractionRows

@[expose] public section

/-!
# Contact models for all normalized block products (§6)

The output constraints are polynomial in the exposed
state. The chain equations are modeled using rational
rows and retraction of the state to its genuine values.
-/

namespace SharpLN.Presentation

open LN Set Annular SmoothSA Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

variable {a B : ℕ} (U : Rectangle B)
  (p : Fin a → Annular.Poly (Fin U.dim) U.length)

def stateResidual (z : ChartSpace U a) :=
  join (fun i => z (left a (hidden U) i) - stateEval U false (p i) z,
    project (right a (hidden U)) (z - resetState U z))

theorem residual_out (z : ChartSpace U a) (i : Fin a) :
    stateResidual U p z (left a (hidden U) i) = z (left a (hidden U) i) - stateEval U false (p i) z :=
  congrFun (left_join _ _) i

theorem residual_param (z : ChartSpace U a) (i : Fin U.dim) :
    stateResidual U p z (paramIndex U a i) = 0 := by
  change project (right a (hidden U)) (stateResidual U p z) _ = _
  rw [stateResidual,right_join]
  change z (paramIndex U a i) - resetState U z (paramIndex U a i) = 0
  rw [resetState_param,sub_self]

theorem residual_entry (z : ChartSpace U a) (s : Bool) (i : Fin U.length) :
    stateResidual U p z (chainIndex U a s i) = stateDefect U s i z := by
  change project (right a (hidden U)) (stateResidual U p z) _ = _
  rw [stateResidual,right_join]
  change z (chainIndex U a s i) - resetState U z (chainIndex U a s i) = _
  rw [resetState_entries]
  rfl

theorem resetState_continuousAt {z : ChartSpace U a} (hz : project (paramIndex U a) z ∈ U.box) :
    ContinuousAt (resetState U) z := by
  refine continuousAt_pi.mpr (fun i => ?_)
  rcases covered_coordinates U i with ⟨i,rfl⟩ | ⟨i,rfl⟩ | ⟨t,i,rfl⟩
  · simp only [resetState_out]; exact (continuous_apply _).continuousAt
  · simp only [resetState_param]; exact (continuous_apply _).continuousAt
  · have he (x : ChartSpace U a) : resetState U x (chainIndex U a t i) =
        x (chainIndex U a t i) - stateDefect U t i x := by
      rw [stateDefect,resetState_entries,sub_sub_cancel]
    simp only [he]
    exact (continuous_apply _).continuousAt.sub (stateDefect_smooth U t i hz).continuousAt

theorem residual_bound (z : ChartSpace U a) : ‖resetState U z-z‖ ≤ ‖stateResidual U p z‖ := by
  rw [norm_sub_rev]
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr (fun i => ?_)
  rcases covered_coordinates U i with ⟨i,rfl⟩ | ⟨i,rfl⟩ | ⟨s,i,rfl⟩
  · simp [resetState_out]
  · simp [resetState_param]
  · have h := norm_le_pi_norm (stateResidual U p z) (chainIndex U a s i)
    rw [residual_entry,stateDefect,← resetState_entries] at h
    exact h

theorem stateResidual_exact {y : U.states → RealSpace a}
    (hy : ∀ i x, x ∈ U.box → onGraph (p i) U.chain.val (complexify x) = (y x i : ℂ))
    {z : ChartSpace U a} (hz : project (paramIndex U a) z ∈ U.box) :
    z ∈ chartPoint U y '' U.box ↔ stateResidual U p z = 0 := by
  constructor
  · rintro ⟨x,hx,rfl⟩
    funext i
    rcases covered_coordinates U i with ⟨i,rfl⟩ | ⟨i,rfl⟩ | ⟨s,i,rfl⟩
    · rw [residual_out,stateEval_point,hy _ _ hx]
      exact sub_eq_zero.mpr (congrFun (chartPoint_out U y x) i)
    · exact residual_param U p _ i
    · rw [residual_entry,stateDefect,chartPoint_param]
      exact sub_eq_zero.mpr (congrFun (chartPoint_entry U s y x) i)
  · intro h
    have he : resetState U z = z :=
      sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa [h] using residual_bound U p z))
    let x := project (paramIndex U a) z
    refine ⟨x,hz,?_⟩
    funext i
    rcases covered_coordinates U i with ⟨i,rfl⟩ | ⟨i,rfl⟩ | ⟨s,i,rfl⟩
    · have hi := congrFun h (left a (hidden U) i)
      rw [residual_out,Pi.zero_apply,sub_eq_zero] at hi
      rw [hi,← he,resetState,stateEval_point,hy _ _ hz]
      exact congrFun (chartPoint_out U y x) i
    · exact congrFun (chartPoint_param U y x) i
    · have hi := congrFun he (chainIndex U a s i)
      rw [resetState_entries] at hi
      exact (congrFun (chartPoint_entry U s y x) i).trans hi

theorem state_model {y : U.states → RealSpace a} (hy : ∀ i, U.test B (fun x => y x i))
    {W : Set (ChartSpace U a)} (hW : W ⊆ project (paramIndex U a) ⁻¹' U.box) :
    Nonempty (ContactModel W (W ∩ chartPoint U y '' U.box) (U.dim+B+1)) := by
  choose p hp he using hy
  let g := stateResidual U p
  have hs : ∀ i, Nonempty (ContactRow W g (fun z => g z i) (U.dim+B+1)) := by
    intro i
    rcases covered_coordinates U i with ⟨i,rfl⟩ | ⟨i,rfl⟩ | ⟨t,i,rfl⟩
    · have hc := U.chain.format_ge
      have hv : BExpr B (fun z => g z (left a (hidden U) i)) := by
        simp only [g,residual_out]
        exact ((BExpr.var _).mono (by omega)).sub (stateEval_cost U _ (hp i))
      exact ⟨(ContactRow.polynomial (W := W) (g := g) hv).some.mono (by omega)⟩
    · simp only [g,residual_param]
      exact ContactRow.polynomial (BExpr.const (d := U.dim+B) 0)
    · simp only [g,residual_entry]
      refine ⟨(stateRow U t i a).contact (resetState U)
        (fun _ hx => denominator_nonzero U (hW hx)) (fun _ hx => stateDefect_smooth U t i (hW hx))
        (fun _ hx => resetState_continuousAt U (hW hx)) ?_ (residual_bound U p)⟩
      intro x hx
      have ho : IsOpen (project (paramIndex U a) ⁻¹' U.box) :=
        (Morse.box_open _ _).preimage (continuous_project _)
      filter_upwards [ho.mem_nhds (hW hx)] with z hz
      exact stateDefect_deriv U t i hz
  refine ⟨⟨g,fun x hx => ?_,fun i => (hs i).some⟩⟩
  exact (and_iff_right hx).trans (stateResidual_exact U p he (hW hx))

theorem BlockProduct.chart_model {m b f d : ℕ} {W H : Set (RealSpace m)}
    (h : BlockProduct ChartBlocks m W H b f d) : Nonempty (ContactModel W H (f+1)) := by
  induction h with
  | free m => exact ⟨(ContactModel.free m).mono (by omega)⟩
  | block h =>
    cases h with
    | exp => exact exp_model
    | state U _ _ hy hW => exact ⟨(state_model U hy hW).some.mono (by unfold hidden; omega)⟩
  | prod _ _ ih ih' =>
    exact ⟨(ih.some.mono (Nat.succ_le_succ (le_max_left _ _))).product
      (ih'.some.mono (Nat.succ_le_succ (le_max_right _ _)))⟩

end

end SharpLN.Presentation
