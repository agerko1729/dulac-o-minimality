module

public import PeriodLogic.Quantify
public import PeriodGeometry.Reflection

@[expose] public section

/-!
# Open balls and bounds on inverse moduli
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Logic

open scoped BigOperators

open SharpLN.LN SharpPeriods.Height SharpPeriods.Boxes Finset Metric

variable {n b d m : ℕ} {f : RealSpace n → ℂ} {r : RealSpace n → ℝ}
  {a z : RealSpace n → Space m}

theorem RealTerm.pos (hr : RealTerm b d r) (hb : 2 ≤ b) : Says b (d+1) (fun x => 0 < r x) :=
  (RealTerm.zero hb).lt hr hb

theorem Term.norm_le (hf : Term b d f) (hr : RealTerm b d r) (hb : 8 ≤ b) :
    Says b (d+2) (fun x => ‖f x‖ ≤ r x) :=
  (hf.norm hb).le (hr.up (by omega)) (by omega)

theorem Term.norm_lt (hf : Term b d f) (hr : RealTerm b d r) (hb : 8 ≤ b) :
    Says b (d+2) (fun x => ‖f x‖ < r x) :=
  (hf.norm hb).lt (hr.up (by omega)) (by omega)

theorem Term.lower (hf : Term b d f) (hr : RealTerm b d r) (hb : 8 ≤ b) :
    Says b (d+3) (fun x => 1 ≤ r x * ‖f x‖) :=
  (RealTerm.one (by omega)).le ((hr.up (Nat.le_succ d)).mul (hf.norm hb) hb) (by omega)

theorem Says.disc (hz : ∀ i, Term b d (fun x => z x i)) (hr : RealTerm b d r) (hb : 8 ≤ b) :
    Says b (d+2) (fun x => z x ∈ polydisc m (r x)) :=
  .every fun i => (hz i).norm_lt hr hb

theorem ball_iff (p q : Space m) (R : ℝ) :
    p ∈ ball q R ↔ 0 < R ∧ ∀ i, ‖p i - q i‖ < R := by
  by_cases hr : 0 < R
  · rw [mem_ball,dist_pi_lt_iff hr]
    simp only [dist_eq_norm,hr,true_and]
  · exact iff_of_false (fun h => hr (dist_nonneg.trans_lt (mem_ball.mp h))) fun h => hr h.1

theorem Says.ball (hz : ∀ i, Term b d (fun x => z x i)) (ha : ∀ i, Term b d (fun x => a x i))
    (hr : RealTerm b d r) (hb : 8 ≤ b) :
    Says b (d+3) (fun x => z x ∈ Metric.ball (a x) (r x)) := by
  simp_rw [ball_iff]
  apply Says.conj ((hr.pos (by omega)).up (by omega))
  exact .every fun i => ((hz i).sub (ha i) hb).norm_lt (hr.up (by omega)) hb

end SharpPeriods.Logic
