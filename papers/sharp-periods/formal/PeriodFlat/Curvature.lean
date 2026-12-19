module

public import PeriodFlat.Differentiate

@[expose] public section

/-!
# Polynomial constraints on solutions

Mixed derivatives annihilate the curvature applied to the state.
For a recovered solution, the defect of the recovery matrix
likewise annihilates the state. Both supply valid elimination rows.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Flat

open scoped BigOperators

open SharpPeriods.Connection Finset MvPolynomial Set Filter

variable {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]


open scoped Topology

namespace Data.Solution

variable {U : Set (Point n)} {x : Point n} {v w : Point n → ι → ℝ}
  {D D₀ : Data n ι} (h : D.Solution U v) (hU : IsOpen U) (hx : x ∈ U)
  {B : Mat n ι}

include h hU hx

theorem cov_apply (hw : Diff w x)
    (he : ∀ z ∈ U, times B v z = scaled D.den w z) (j : Fin n) :
    times (D.cov j B) v x = eval x D.den • eval x D.den • dv j w x := by
  have hv : Diff v x := h.diff _ hx
  have hb := he x hx
  have hh := dv_congr (Filter.Eventually.mono (hU.mem_nhds hx) he) j
  rw [dv_times B hv, dv_scaled D.den hw] at hh
  unfold times scaled at hh hb
  unfold times cov
  rw [map_add, map_sub, evalM_scale, evalM_scale, map_mul,
    Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    ← Matrix.mulVec_mulVec, hb, ← h.ode _ hx j, Matrix.mulVec_smul]
  rw [smul_comm (eval x (pderiv j D.den)), sub_add_eq_add_sub, ← smul_add, hh, smul_add,
    add_sub_cancel_left]

theorem curvature (i j : Fin n) : times (D.curl i j) v x = 0 := by
  have he (a b : Fin n) := h.cov_apply hU hx (h.twice hU hx b)
    (B := D.num b) (fun z hz => (h.ode z hz b).symm) a
  unfold times Data.curl
  rw [map_sub, Matrix.sub_mulVec]
  change times _ _ _ - times _ _ _ = _
  rw [he i j, he j i, h.mixed hU hx i j, sub_self]

theorem recovery (h₀ : D₀.Solution U w)
    (he : ∀ z ∈ U, times B v z = scaled D.den w z) (j : Fin n) :
    times (D.gap D₀ B j) v x = 0 := by
  have hb := he x hx
  have hh := h.cov_apply hU hx (h₀.diff _ hx) he j
  unfold times scaled at hb
  unfold times at hh
  unfold times Data.gap
  rw [map_sub, evalM_scale, evalM_scale, map_mul, Matrix.sub_mulVec, Matrix.smul_mulVec,
    Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, hh, hb, Matrix.mulVec_smul, ← h₀.ode x hx j]
  rw [smul_comm (eval x D₀.den), smul_comm (eval x D₀.den), sub_self]

end Data.Solution

end SharpPeriods.Flat
