module

public import SharpLN.OrdinaryIdeal
public import SharpLN.OrdinaryLieSeries

@[expose] public section

/-!
# Horizontal cancellation in the endpoint series

Suppose the velocity derivative W has bracket Y with the
flow field V, and that Y commutes with V modulo the flat
ideal. On each observable independent of the velocity, the
W derivative of one term in the series cancels the Y
derivative of the previous term.
-/

namespace SharpLN.Ordinary

open MvPolynomial PathPolynomial

noncomputable section

set_option autoImplicit false

variable {σ : Type*} [Fintype σ] (V W Y : PolyField σ) (x : σ → ℝ) (p : MvPolynomial σ ℝ)

theorem lie_next (n : ℕ) : diff V (lie V p n) = C (n+1 : ℝ) * lie V p (n+1) := by
  have h : (n+1 : ℝ) ≠ 0 := by positivity
  rw [lie, ← mul_assoc, ← map_mul, mul_inv_cancel₀ h, map_one, one_mul]

variable {V W Y x p}

theorem flat_cancel (hw : bracket W V = Y) (hy : ∀ j, bracket Y V j ∈ flatIdeal V x)
    (hp : diff W p = 0) (n : ℕ) :
    diff W (lie V p (n+1)) - diff Y (lie V p n) ∈ flatIdeal V x := by
  have hcomm (q : MvPolynomial σ ℝ) :
      diff W (diff V q) = diff Y q + diff V (diff W q) := by
    rw [← sub_eq_iff_eq_add, ← diff_bracket, hw]
  induction n with
  | zero => simp [lie, hcomm, hp]
  | succ n ih =>
    let t := (n+1+1 : ℝ)
    have ht : t ≠ 0 := by unfold t; positivity
    let Q := diff W (lie V p (n+1+1)) - diff Y (lie V p (n+1))
    have he : C t * Q =
        diff V (diff W (lie V p (n+1)) - diff Y (lie V p n)) -
        (diff Y (diff V (lie V p n)) - diff V (diff Y (lie V p n))) := by
      dsimp only [Q]
      rw [mul_sub, ← diff_C_mul, show t = (↑(n+1) : ℝ) + 1 by simp [t],
        ← lie_next, hcomm, diff_sub, lie_next V p n, diff_C_mul]
      simp only [Nat.cast_add, Nat.cast_one, map_add, map_one]
      ring
    have hh : C t * Q ∈ flatIdeal V x := he.symm ▸
      (flatIdeal V x).sub_mem (flat_diff ih) (flat_bracket Y hy)
    have hr := (flatIdeal V x).mul_mem_left (C t⁻¹) hh
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ ht, map_one, one_mul] at hr
    exact hr

def value (V : PolyField σ) (x : σ → ℝ) (j : σ) := eval x (V j)

theorem derivative_sum {R : ℝ} (hr : 1 ≤ R) (hx : ‖x‖ < R) (hs : Converges (lie V p) R)
    (W : PolyField σ) : HasSum (fun n => eval x (diff W (lie V p n)))
      (fderiv ℝ (flow V p) x (value W x)) := by
  unfold flow
  rw [(hs.hasFDerivAt hr hx).fderiv]
  have h := (ContinuousLinearMap.apply ℝ ℝ (value W x)).hasSum (hs.gradSum hr hx)
  change HasSum (fun n => gradient (lie V p n) x (fun i => eval x (W i)))
    (gradSeries (lie V p) x (value W x)) at h
  simpa only [gradient_diff] using h

/-- This differential identity is ambient, including off the graph. -/
theorem flow_kills {R : ℝ} (hr : 1 ≤ R) (hx : ‖x‖ < R) (hs : Converges (lie V p) R)
    (hw : bracket W V = Y) (hy : ∀ j, bracket Y V j ∈ flatIdeal V x)
    (hp : diff W p = 0) :
    fderiv ℝ (flow V p) x (value Y x - value W x) = 0 := by
  have he (n : ℕ) : eval x (diff W (lie V p (n+1))) = eval x (diff Y (lie V p n)) := by
    have h := flat_eval (flat_cancel hw hy hp n)
    rwa [map_sub, sub_eq_zero] at h
  have h := (hasSum_nat_add_iff' 1).mpr (derivative_sum hr hx hs W)
  simp only [he, Finset.sum_range_one, show lie V p 0 = p from rfl, hp, map_zero, sub_zero] at h
  rw [map_sub, sub_eq_zero]
  exact (derivative_sum hr hx hs Y).unique h

end
end SharpLN.Ordinary
