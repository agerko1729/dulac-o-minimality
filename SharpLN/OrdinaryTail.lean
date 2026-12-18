module

public import SharpLN.OrdinaryLieSeries

@[expose] public section

/-!
# Size of the derivative error in the Lie series

On a fixed larger polydisc, shrinking the field makes the
endpoint derivative arbitrarily close to the differential of
its zeroth term, uniformly in the coefficients.
-/

namespace SharpLN.Ordinary

open MvPolynomial

noncomputable section

set_option autoImplicit false

private theorem decay {t : ℝ} (h : 0 ≤ t) (ht : t ≤ 1 / 4) (n : ℕ) :
    (n+2 : ℝ) * t^(n+1) ≤ 2 * t * (1/2)^n := by
  have hn : (n+2 : ℝ) ≤ 2^(n+1) := by
    exact_mod_cast (Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := n+1)))
  calc
    _ ≤ 2^(n+1) * t^(n+1) := mul_le_mul_of_nonneg_right hn (by positivity)
    _ = 2*t*(2*t)^n := by rw [← mul_pow, pow_succ']
    _ ≤ _ := by gcongr; linarith

variable {σ : Type*} [Fintype σ] (V : σ → MvPolynomial σ ℝ) (p : MvPolynomial σ ℝ)
  {D : ℕ} {M R : ℝ}

theorem flow_error (hd : ∀ i, (V i).totalDegree ≤ D) (hp : p.totalDegree ≤ D)
    (hM : 0 ≤ M) (hv : ∀ i, realNorm (V i) ≤ M) (hr : 1 ≤ R) (ht : scale σ D M R ≤ 1/4)
    {x : σ → ℝ} (hx : ‖x‖ < R) :
    ‖fderiv ℝ (flow V p) x - gradient p x‖ ≤
      4 * Fintype.card σ * D * realNorm p * R^D * scale σ D M R := by
  let t := scale σ D M R
  let b := Fintype.card σ * (D : ℝ) * realNorm p * R^D
  have hb : 0 ≤ b := by have := realNorm_nonneg p; unfold b; positivity
  have ht' : 0 ≤ t := by unfold t scale; positivity
  have hs := lie_converges V p hd hp hM hv hr (ht.trans_lt (by norm_num))
  have hg := (hasSum_nat_add_iff' 1).mpr (hs.gradSum hr hx)
  rw [Finset.sum_range_one, show lie V p 0 = p from rfl, ← (hs.hasFDerivAt hr hx).fderiv] at hg
  have hle (n : ℕ) : ‖gradient (lie V p (n+1)) x‖ ≤ (b * 2 * t) * (1/2)^n := by
    have h := gradient_bound (lie V p (n+1)) hr (fun i => (norm_le_pi_norm x i).trans hx.le)
    have hm := mul_le_mul_of_nonneg_left (lie_moment V p hd hp hM hv hr 1 (n+1))
      (Nat.cast_nonneg (α := ℝ) (Fintype.card σ))
    have h' : ‖gradient (lie V p (n+1)) x‖ ≤ b * ((n+2 : ℝ) * t^(n+1)) := by
      refine h.trans ?_
      simpa only [moment, Nat.cast_add, Nat.cast_one, pow_one, b, t, mul_assoc, add_assoc, one_add_one_eq_two]
        using hm
    simpa only [mul_assoc] using h'.trans (mul_le_mul_of_nonneg_left (decay ht' ht n) hb)
  have hh := hg.norm_le_of_bounded (hasSum_geometric_two.mul_left (b * 2 * t)) hle
  refine hh.trans_eq ?_
  unfold b t
  ring

end
end SharpLN.Ordinary
