module

public import PeriodGeometry.Shift
import SharpLN.AnnularSlice

@[expose] public section

/-!
# Horizontal matrices on the logarithmic cover

Unwrap the Euler variables and assume given a holomorphic
rectangular matrix and its right monodromy logarithms. Cancel
the continuation law, descend, and differentiate on the whole
polydisc. Continuity at the axes will follow from the radial bound.
-/

noncomputable section

set_option autoImplicit false

open Matrix SharpLN.LN SharpPeriods.Exponential

namespace SharpPeriods.Boxes

open Cover

variable {n s l r : ℕ} {R : ℝ}

/-- The lifted equation has ordinary derivatives since its first
`s` variables are logarithms. The monodromies act from the right. -/
structure LogSolution (n s l r : ℕ) (R : ℝ) where
  axes : s ≤ n
  left : Fin n → Space n → Mat l
  residue : Fin s → Mat r
  commute : Commuting residue
  value : Space n → Rect l r
  analytic : ∀ w ∈ domain n s R, ∀ a b, AnalyticAt ℂ (fun v => value v a b) w
  eqn : ∀ w ∈ domain n s R, ∀ j a b, deriv (fun u => value (Function.update w j u) a b) (w j) =
    (left j (proj s w) * value w) a b
  continuation : ∀ w ∈ domain n s R, ∀ w', proj s w' = proj s w →
    value w' = value w * flow axes residue (w'-w)

namespace LogSolution

variable (Y : LogSolution n s l r R) (t : ℕ)

def gauge (w : Space n) := Y.value w * flow Y.axes (shifted t Y.residue) w

def reduced (z : Space n) : Rect l r :=
  fun a b => descend s (fun w => Y.gauge t w a b) z

theorem invariant (a : Fin l) (b : Fin r) : Invariant s R (fun w => Y.gauge t w a b) := by
  intro w hw w' he
  simp only [gauge, Y.continuation _ hw _ he, Matrix.mul_assoc,
    commute_shift_cancel _ _ Y.commute he t]

theorem reduced_proj {w : Space n} (hw : w ∈ domain n s R) :
    Y.reduced t (proj s w) = Y.gauge t w := by
  ext a b
  exact descend_proj (Y.invariant t a b) hw

theorem reduced_singular {z : Space n} (hz : z ∉ regular n s) : Y.reduced t z = 0 := by
  ext a b
  simp only [reduced, descend, hz, ↓reduceIte, Matrix.zero_apply]

theorem gauge_analytic (a : Fin l) (b : Fin r) :
    AnalyticOnNhd ℂ (fun w => Y.gauge t w a b) (domain n s R) := by
  intro w hw
  simp only [gauge, Matrix.mul_apply]
  exact Finset.analyticAt_fun_sum _ fun i _ =>
    (Y.analytic w hw a i).mul (flow_analytic Y.axes (shifted t Y.residue) w i b)

theorem reduced_analytic {z : Space n} (hz : z ∈ polydisc n R) (hr : z ∈ regular n s)
    (a : Fin l) (b : Fin r) : AnalyticAt ℂ (fun u => Y.reduced t u a b) z :=
  descend_analytic (Y.invariant t a b) (Y.gauge_analytic t a b) hz hr

theorem recover {w : Space n} (hw : w ∈ domain n s R) :
    Y.reduced t (proj s w) * flow Y.axes (shifted t Y.residue) (-w) = Y.value w := by
  rw [Y.reduced_proj t hw, gauge, Matrix.mul_assoc, ← flow_add _ _ (Y.commute.shifted t),
    add_neg_cancel, flow_zero, Matrix.mul_one]

theorem increment (z : Space n) : Y.reduced (t+1) z = pole Y.axes z • Y.reduced t z := by
  by_cases hz : z ∈ regular n s
  · have he (u : ℕ) : Y.reduced u z = Y.gauge u (principal s z) := by
      ext a b
      simp only [reduced, descend, hz, ↓reduceIte]
    rw [he, he, gauge, gauge, flow_shifted, flow_shifted, proj_principal hz,
      pow_succ', Matrix.mul_smul, Matrix.mul_smul, smul_smul]
  · rw [Y.reduced_singular _ hz, Y.reduced_singular _ hz, smul_zero]

private theorem deriv_product {V : ℂ → Rect l r} {W : ℂ → Mat r}
    {L : Rect l r} {M : Mat r} {z : ℂ}
    (hV : ∀ a b, HasDerivAt (fun u => V u a b) (L a b) z)
    (hW : ∀ a b, HasDerivAt (fun u => W u a b) (M a b) z) (a : Fin l) (b : Fin r) :
    HasDerivAt (fun u => (V u * W u) a b) ((L*W z + V z*M) a b) z := by
  simp only [Matrix.add_apply, Matrix.mul_apply, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum (fun i _ => (hV a i).mul (hW i b))

theorem gauge_deriv {w : Space n} (hw : w ∈ domain n s R) (j : Fin n) (a : Fin l) (b : Fin r) :
    HasDerivAt (fun u => Y.gauge t (Function.update w j u) a b)
      ((Y.left j (proj s w) * Y.gauge t w + rightTerm t Y.residue (Y.gauge t w) j) a b) (w j) := by
  have hv (a : Fin l) (b : Fin r) :
      HasDerivAt (fun u => Y.value (Function.update w j u) a b) ((Y.left j (proj s w)*Y.value w) a b) (w j) := by
    rw [← Y.eqn w hw]
    exact (SharpLN.Annular.coordinate_diff (Y.analytic _ hw a b).differentiableAt j).hasDerivAt
  have h := deriv_product (V := fun u => Y.value (Function.update w j u))
    (W := fun u => flow Y.axes (shifted t Y.residue) (Function.update w j u)) hv
    (flow_deriv _ _ (Y.commute.shifted t) w j) a b
  simpa only [gauge, Function.update_eq_self, ← mul_shifted, Matrix.mul_assoc] using h

/-- At a singular point each mixed derivative and both sides of
the regularized system vanish. -/
theorem reduced_eqn {z : Space n} (hz : z ∈ polydisc n R) (j : Fin n) (a : Fin l) (b : Fin r) :
    mixed s (fun u => Y.reduced t u a b) z j =
      (Y.left j z * Y.reduced t z + rightTerm t Y.residue (Y.reduced t z) j) a b := by
  by_cases he : z ∈ regular n s
  · let w := principal s z
    have h : proj s w = z := proj_principal he
    have hw : w ∈ domain n s R := by simpa [domain, h] using hz
    rw [← h, Y.reduced_proj t hw]
    exact (descend_mixed (Y.invariant t a b) (Y.gauge_analytic t a b) hw j).trans
      (Y.gauge_deriv t hw j a b).deriv
  · rw [← mul_shifted, Y.reduced_singular t he, Matrix.mul_zero, Matrix.zero_mul, add_zero]
    exact mixed_singular he j

end LogSolution

end SharpPeriods.Boxes
