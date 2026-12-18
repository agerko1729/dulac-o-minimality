module

public import SharpLN.ChartMember
import Mathlib.Tactic.Linarith

/-!
# The chart on the zero-dimensional cell
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN.LN.Charts

noncomputable section

open Annular Annular.Refinement

theorem atlas_nil (δ : ℝ) (r : Bool) {k : ℕ} (hk : 2 ≤ k) : Atlas .nil δ k r := by
  classical
  let e : Fin 0 → Refinement.Axis := Fin.elim0
  let h := Real.log 2
  have he : Real.exp h = 2 := Real.exp_log (by norm_num)
  have hp : 0 < h := Real.log_pos (by norm_num)
  have hs : h ≤ 1 := by
    change Real.log 2 ≤ 1
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hlow : 1 / 2 ≤ h := by
    have h' := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)
    rw [Real.log_inv] at h'
    linarith
  have hk' : (2 : ℝ) ≤ k := Nat.cast_le.mpr hk
  have hi : 1 / h ≤ (k : ℝ) := ((div_le_iff₀ hp).mpr (show 1 ≤ 2 * h by linarith)).trans hk'
  let U : Frame .nil δ h e 0 k := {
    chain := {
      format_ge := hk
      dim_le := by simp
      length_le := Nat.zero_le _
      enlarged := Real.one_lt_exp_iff.mpr hp
      gap_le := by rw [he]; linarith
      val _ := 0
      rule i := i.elim0
      holomorphic _ _ := differentiableAt_const _
      bounded _ _ i := i.elim0
      degree_le i := i.elim0
      norm_le i := i.elim0
      ode _ _ i := i.elim0
    }
    map _ := 0
    coord i := i.elim0
    entry _ i := i.elim0
    into _ _ := Set.mem_univ _
    multiplier i := i.elim0
    degree_le i := i.elim0
    norm_le i := i.elim0
    frame_eq _ _ i := i.elim0
  }
  obtain ⟨V, hv⟩ := member (r := r) U (by simp [Cell.dim]) le_rfl hp hs he.le hi
    (fun _ _ _ _ _ => Subsingleton.elim _ _) (fun _ _ _ _ => trivial)
  refine ⟨{V}, by simp; omega, fun z _ _ => ⟨V, Finset.mem_singleton_self _, ?_⟩⟩
  rw [Subsingleton.elim z (U.map 0)]
  exact hv 0 ((count_iff _ _).mpr fun i => i.elim0) (fun _ i => i.elim0)

end

end SharpLN.LN.Charts
